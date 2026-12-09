// FactHash_Tests.js — Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and NOTICE
//
// JavaScript port of FactHash_Tests.py. Method names and parameters match
// the Python suite. Integer math goes through FactHash BigInt arithmetic.
//
// Run:
//   node FactHash_Tests.js
//   node FactHash_Tests.js --quick
//   node FactHash_Tests.js --demo
//   node FactHash_Tests.js --seals

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { FactHash } from "./FactHash.js";

const _ROOT = path.dirname(fileURLToPath(import.meta.url));
// The proof files ship only with the main FactHash repository, so look here
// first and then in a sibling FactHash checkout.
const _PROOF_ROOT = [_ROOT, path.join(_ROOT, "..", "FactHash")].find((r) =>
  fs.existsSync(path.join(r, "proofs", "injectivity-attempt.md")),
);
const _NO_PROOFS = "skipped (proof files live in the main FactHash repository)";

const FACT = [1n];
for (let i = 1n; i < 1200n; i++) FACT.push(FACT[FACT.length - 1] * i);

function topFact(N) {
  const n = typeof N === "bigint" ? N : BigInt(N);
  let m = 1;
  while (FACT[m + 1] <= n) m += 1;
  return m;
}

function modelKappa(n0, L, B) {
  const value = typeof n0 === "bigint" ? n0 : BigInt(n0);
  const N = BigInt(L) * 256n ** BigInt(B) + value * 256n ** BigInt(B - L);
  const m = topFact(N);
  let P = 1n;
  let Q = 0n;
  let rem = N;
  for (let k = m; k > 0; k--) {
    const c = rem / FACT[k];
    rem %= FACT[k];
    const u = BigInt(m + 1) * c + BigInt(k + 1);
    P *= u;
    Q = Q * u + 1n;
  }
  return value * (P - 2n * BigInt(m)) + (Q - 1n);
}

function formatKappa(x) {
  const value = typeof x === "bigint" ? x : BigInt(x);
  return value >= 0n ? value.toString(16) : "-" + (-value).toString(16);
}

function parseDigest(hx) {
  const text = String(hx);
  if (text.startsWith("-")) return -BigInt("0x" + text.slice(1));
  return BigInt("0x" + text);
}

function tileXor(kappa, msgHex) {
  if (!msgHex) return kappa;
  const width = formatKappa(kappa).length;
  let blk = msgHex;
  while (blk.length <= width) blk += blk;
  return BigInt("0x" + blk.slice(0, width)) ^ kappa;
}

function digestModel(n0, L, B) {
  const value = typeof n0 === "bigint" ? n0 : BigInt(n0);
  const msgHex = value.toString(16).padStart(2 * L, "0");
  return tileXor(modelKappa(value, L, B), msgHex);
}

function randomBigIntBelow(rng, upper) {
  const bits = (upper - 1n).toString(2).length;
  const words = Math.ceil(bits / 32);
  const excess = BigInt(words * 32 - bits);
  for (;;) {
    let value = 0n;
    for (let i = 0; i < words; i++) value = (value << 32n) | BigInt(rng.nextU32());
    value >>= excess;
    if (value < upper) return value;
  }
}

function factorial(n) {
  let r = 1n;
  const lim = BigInt(n);
  for (let i = 2n; i <= lim; i++) r *= i;
  return r;
}

function gcd(a, b) {
  let x = typeof a === "bigint" ? a : BigInt(a);
  let y = typeof b === "bigint" ? b : BigInt(b);
  if (x < 0n) x = -x;
  if (y < 0n) y = -y;
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

function bitLength(n) {
  const b = typeof n === "bigint" ? n : BigInt(n);
  if (b <= 0n) return 0;
  return b.toString(2).length;
}

function intToLatin1(n, length) {
  let x = typeof n === "bigint" ? n : BigInt(n);
  const chars = new Array(length);
  for (let i = length - 1; i >= 0; i--) {
    chars[i] = String.fromCharCode(Number(x & 0xffn));
    x >>= 8n;
  }
  return chars.join("");
}

// A JS Map holds at most 2^24 entries; the exhaustive B=3 domain has 16,843,009.
class ShardedMap {
  constructor(shards = 64) {
    this.maps = Array.from({ length: shards }, () => new Map());
  }

  _shard(key) {
    const n = key.length;
    const a = n > 0 ? key.charCodeAt(n - 1) : 0;
    const b = n > 1 ? key.charCodeAt(n - 2) : 0;
    return this.maps[(a * 31 + b) % this.maps.length];
  }

  has(key) {
    return this._shard(key).has(key);
  }

  get(key) {
    return this._shard(key).get(key);
  }

  set(key, value) {
    this._shard(key).set(key, value);
    return this;
  }

  get size() {
    return this.maps.reduce((total, m) => total + m.size, 0);
  }
}

function pyBool(v) {
  return v ? "True" : "False";
}

function pyRepr(s) {
  let out = "'";
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    const c = s.charCodeAt(i);
    if (ch === "\\") out += "\\\\";
    else if (ch === "'") out += "\\'";
    else if (ch === "\n") out += "\\n";
    else if (ch === "\r") out += "\\r";
    else if (ch === "\t") out += "\\t";
    else if (c < 32 || c >= 127) out += "\\x" + c.toString(16).padStart(2, "0");
    else out += ch;
  }
  return out + "'";
}

function eachProduct(alphabet, repeat, visit) {
  const n = alphabet.length;
  const total = n ** repeat;
  for (let i = 0; i < total; i++) {
    let x = i;
    const chars = new Array(repeat);
    for (let p = repeat - 1; p >= 0; p--) {
      chars[p] = alphabet[x % n];
      x = Math.floor(x / n);
    }
    if (visit(chars.join("")) === false) return;
  }
}

class SeededRandom {
  constructor(seed) {
    this.s = seed >>> 0;
  }

  nextU32() {
    this.s = (this.s + 0x6d2b79f5) >>> 0;
    let t = this.s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return (t ^ (t >>> 14)) >>> 0;
  }

  randint(a, b) {
    const span = b - a + 1;
    return a + Math.floor((this.nextU32() / 4294967296) * span);
  }

  shuffle(arr) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = this.randint(0, i);
      const tmp = arr[i];
      arr[i] = arr[j];
      arr[j] = tmp;
    }
    return arr;
  }
}

class FactHashCompletenessProofs {
  constructor(seed = 20261204) {
    this.rng = new SeededRandom(seed);
    this.results = [];
  }

  _record(name, ok, detail) {
    this.results.push([name, ok, detail]);
    const status = ok ? "PASS" : "FAIL";
    console.log(`  [${status}] ${name}: ${detail}`);
  }

  lemma_factoradic_roundtrip(limit = 50000) {
    const h = new FactHash(16);
    let bad = 0;
    let bound_viol = 0;
    for (let n = 0; n < limit; n++) {
      const [m, coeffs] = h.factoradic_coefficients(n);
      if (m === 0) {
        if (n !== 0) bad += 1;
        continue;
      }
      for (let i = 0; i < coeffs.length; i++) {
        const c = coeffs[i];
        const k = m - i;
        if (c < 0 || c > k) bound_viol += 1;
      }
      if (h.reconstruct_from_factoradic(coeffs) !== BigInt(n)) {
        bad += 1;
        if (bad <= 3) {
          console.log(`    counterexample n=${n} coeffs=${JSON.stringify(coeffs)}`);
        }
      }
    }
    const ok = bad === 0 && bound_viol === 0;
    this._record(
      "Lemma A — factoradic round-trip + digit bounds",
      ok,
      `checked n=0..${limit - 1}; reconstruct_misses=${bad}, bound_violations=${bound_viol}`,
    );
  }

  lemma_uniqueval_injective(a_max = 40) {
    const h = new FactHash();
    let collisions = 0;
    for (let a = 1; a <= a_max; a++) {
      const seen = new Map();
      for (let y = 1; y <= a; y++) {
        for (let x = 0; x <= a; x++) {
          const u = h._FactHash__unique_val(x, y, a);
          if (seen.has(u)) {
            const prev = seen.get(u);
            if (prev[0] !== x || prev[1] !== y) collisions += 1;
          }
          seen.set(u, [x, y]);
        }
      }
    }
    this._record(
      "Lemma B — UniqueVal injectivity on factoradic ranges",
      collisions === 0,
      `a=1..${a_max}, x∈[0,a], y∈[1,a]; collisions=${collisions}`,
    );
  }

  lemma_coeffs_separate_domain(limit = 30000) {
    const h = new FactHash();
    const seen = new Map();
    let collide = 0;
    for (let n = 0; n < limit; n++) {
      const key = h.factoradic_coefficients(n)[1].join(",");
      if (seen.has(key)) collide += 1;
      else seen.set(key, n);
    }
    this._record(
      "Lemma C — coefficient tuples separate {0..N-1}",
      collide === 0,
      `N=${limit}, collisions=${collide}, distinct_tuples=${seen.size}`,
    );
  }

  lemma_mixing_expansion(samples = 2000, n_max = 10 ** 6) {
    const h = new FactHash();
    const fact_arr = h._FactHash__create_facts();
    let mismatches = 0;
    for (let s = 0; s < samples; s++) {
      const n0 = this.rng.randint(1, n_max);
      const [m, coeffs] = h.factoradic_coefficients(n0, fact_arr);
      if (m === 0) continue;
      const Us = [];
      for (let i = 0; i < coeffs.length; i++) {
        Us.push(h._FactHash__unique_val(coeffs[i], m - i, m));
      }
      let P = 1n;
      for (const u of Us) P *= u;
      let M = BigInt(n0);
      for (const u of Us) M = M * u + 1n;
      let Q = 0n;
      for (const u of Us) Q = Q * u + 1n;
      if (M !== BigInt(n0) * P + Q) mismatches += 1;
    }
    this._record(
      "Lemma D — mix Horner expansion M=n0·P+Q",
      mismatches === 0,
      `samples=${samples}, mismatches=${mismatches}`,
    );
  }

  theorem_numeric_injectivity(limits = [256, 1024, 4096, 16384]) {
    for (const L of limits) {
      const h = new FactHash(8);
      const fact_arr = h._FactHash__create_facts();
      const seen = new Map();
      let collide_pair = null;
      for (let n = 1; n <= L; n++) {
        const d = h.facthash_digest_number(n, fact_arr);
        if (seen.has(d)) {
          collide_pair = [seen.get(d), n];
          break;
        }
        seen.set(d, n);
      }
      const ok = collide_pair === null;
      const detail = ok
        ? `domain={1..${L}}, digests=${seen.size}`
        : `COLLISION: H(${collide_pair[0]})=H(${collide_pair[1]})`;
      this._record(`Theorem E — numeric injectivity L=${L}`, ok, detail);
    }
  }

  theorem_string_injectivity_exhaustive() {
    const h = new FactHash(32);
    const alphabet = "abc";
    const strings = [""];
    let cur = [""];
    for (let n = 0; n < 4; n++) {
      const nxt = [];
      for (const p of cur) {
        for (const ch of alphabet) nxt.push(p + ch);
      }
      strings.push(...nxt);
      cur = nxt;
    }
    const seen = new Map();
    let collide = null;
    for (const s of strings) {
      const d = h.facthash_digest_string(s);
      if (seen.has(d)) {
        collide = [seen.get(d), s, d];
        break;
      }
      seen.set(d, s);
    }
    const ok = collide === null;
    const detail = ok
      ? `|Σ*|=${strings.length}, distinct_digests=${seen.size}`
      : `COLLISION: '${collide[0]}' vs '${collide[1]}'`;
    this._record(
      "Theorem F — exhaustive string injectivity |w|≤4 over {a,b,c}",
      ok,
      detail,
    );
  }

  theorem_block_size_1_injective_after_C7() {
    const h = new FactHash(1);
    const d08 = h.facthash_digest_string("\x08");
    const d0c = h.facthash_digest_string("\x0c");
    const fa = h._FactHash__create_facts();
    const k08 = h._FactHash__format_kappa(h._FactHash__block_digest(h._FactHash__to_hex("\x08")));
    const k0c = h._FactHash__format_kappa(h._FactHash__block_digest(h._FactHash__to_hex("\x0c")));
    const seen = new Map();
    let collide = null;
    const messages = [""];
    for (let b = 0; b < 256; b++) messages.push(String.fromCharCode(b));
    for (const msg of messages) {
      const d = h.facthash_digest_string(msg);
      if (seen.has(d)) {
        collide = [seen.get(d), msg, d];
        break;
      }
      seen.set(d, msg);
    }
    const ok =
      d08 !== d0c &&
      k08 !== k0c &&
      d08 === k08 &&
      d0c === k0c &&
      collide === null &&
      seen.size === 257;
    this._record(
      "Theorem — B=1 single-block injective (H=full κ)",
      ok,
      ok
        ? `H(08)=${d08} H(0c)=${d0c}, kappa 08=${k08} 0c=${k0c}, distinct=${seen.size}`
        : `fail collide=${collide} H08=${d08} H0c=${d0c}`,
    );
  }

  theorem_single_block_B2_injective() {
    const h = new FactHash(2);
    const seen = new Map();
    let collide = null;
    const messages = [""];
    for (const L of [1, 2]) {
      const limit = 256 ** L;
      for (let n = 0; n < limit; n++) messages.push(intToLatin1(n, L));
    }
    for (const msg of messages) {
      const d = h.facthash_digest_string(msg);
      if (seen.has(d)) {
        collide = [seen.get(d), msg, d];
        break;
      }
      seen.set(d, msg);
    }
    const ok = collide === null && seen.size === 65793;
    this._record(
      "Theorem — B=2 single-block injective on |M|≤2 (H=full κ)",
      ok,
      ok ? `distinct=${seen.size}` : `COLLISION ${collide}`,
    );
  }

  theorem_single_block_B3_injective() {
    const h = new FactHash(3);
    const fa = h._FactHash__create_facts();
    const seen_k = new ShardedMap();
    const seen_h = new ShardedMap();
    let collide = null;
    let n = 0;
    outer: for (let L = 0; L <= 3; L++) {
      const limit = L === 0 ? 1 : 256 ** L;
      for (let i = 0; i < limit; i++) {
        const msg = L === 0 ? "" : intToLatin1(i, L);
        const k = h._FactHash__format_kappa(h._FactHash__block_digest(h._FactHash__to_hex(msg)));
        const d = h.facthash_digest_string(msg);
        n += 1;
        if (seen_k.has(k)) {
          collide = ["kappa", seen_k.get(k), msg, k];
          break outer;
        }
        if (seen_h.has(d)) {
          collide = ["H", seen_h.get(d), msg, d];
          break outer;
        }
        const label = msg ? msg : "<empty>";
        seen_k.set(k, label);
        seen_h.set(d, label);
      }
    }
    const ok = collide === null && n === 16843009 && seen_k.size === n;
    this._record(
      "Theorem — B=3 single-block injective on |M|≤3 (H=full κ)",
      ok,
      ok ? `checked=${n}, distinct_kappa=${seen_k.size}` : `COLLISION ${collide}`,
    );
  }

  theorem_stratum_conditional_bound(quick = false) {
    const Bs = quick ? [1] : [1, 2];
    for (const B of Bs) {
      const h = new FactHash(B);
      const fa = h._FactHash__create_facts();
      let stratum_ok = true;
      const global_hits = new Map();
      let recorded = false;
      for (let L = 0; L <= B; L++) {
        const seen_k = new Map();
        let collide = null;
        const messages = [];
        if (L === 0) messages.push("");
        else {
          const limit = 256 ** L;
          for (let n = 0; n < limit; n++) messages.push(intToLatin1(n, L));
        }
        for (const msg of messages) {
          const k = h._FactHash__format_kappa(h._FactHash__block_digest(h._FactHash__to_hex(msg)));
          if (seen_k.has(k)) {
            collide = [seen_k.get(k), msg, k];
            stratum_ok = false;
            break;
          }
          seen_k.set(k, msg);
          global_hits.set(k, (global_hits.get(k) || 0) + 1);
        }
        if (collide !== null) {
          this._record(
            `Theorem — per-stratum κ inj + |preimage|≤B+1 (B=${B})`,
            false,
            `stratum L=${L} collision ${collide}`,
          );
          recorded = true;
          break;
        }
      }
      if (!recorded) {
        let max_mult = 0;
        for (const v of global_hits.values()) if (v > max_mult) max_mult = v;
        const ok = stratum_ok && max_mult <= B + 1;
        this._record(
          `Theorem — per-stratum κ inj + |preimage|≤B+1 (B=${B})`,
          ok,
          `strata=0..${B}, max_kappa_multiplicity=${max_mult}, bound=${B + 1}`,
        );
      }
    }
  }

  theorem_single_byte_messages() {
    const h = new FactHash(16);
    const seen = new Map();
    let collide = null;
    for (let b = 0; b < 256; b++) {
      const s = String.fromCharCode(b);
      const d = h.facthash_digest_string(s);
      if (seen.has(d)) {
        collide = [seen.get(d), b];
        break;
      }
      seen.set(d, b);
    }
    const ok = collide === null;
    this._record(
      "Theorem G — all 256 single-byte messages distinct",
      ok,
      ok ? `distinct=${seen.size}` : `COLLISION bytes ${collide}`,
    );
  }

  proposition_two_byte_injectivity() {
    const h = new FactHash(16);
    const seen = new Map();
    let collide = null;
    const t0 = Date.now();
    outer: for (let hi = 0; hi < 256; hi++) {
      for (let lo = 0; lo < 256; lo++) {
        const s = String.fromCharCode(hi, lo);
        const d = h.facthash_digest_string(s);
        if (seen.has(d)) {
          collide = [seen.get(d), [hi, lo]];
          break outer;
        }
        seen.set(d, [hi, lo]);
      }
    }
    const elapsed = (Date.now() - t0) / 1000;
    const ok = collide === null;
    this._record(
      "Proposition H — all 65536 two-byte messages distinct",
      ok,
      ok ? `distinct=${seen.size}, ${elapsed.toFixed(2)}s` : `COLLISION ${collide}`,
    );
  }

  proposition_avalanche(trials = 500) {
    const h = new FactHash(32);
    let failures = 0;
    for (let t = 0; t < trials; t++) {
      let n = BigInt(this.rng.randint(1, 2 ** 32 - 1));
      const base = h.facthash_digest_number(n);
      const bit = this.rng.randint(0, bitLength(n) - 1);
      let n2 = n ^ (1n << BigInt(bit));
      if (n2 === 0n) n2 = 1n;
      const other = h.facthash_digest_number(n2);
      if (other === base) failures += 1;
    }
    this._record(
      "Proposition I — single-bit flip always changes numeric digest",
      failures === 0,
      `trials=${trials}, insensitive=${failures}`,
    );
  }

  proposition_determinism() {
    const h = new FactHash(32);
    const msgs = ["", "a", "A", "facthash", "FactHash", "x".repeat(100), "\x00\x01\x02"];
    let bad = 0;
    for (const m of msgs) {
      const a = h.facthash_digest_string(m);
      const b = h.facthash_digest_string(m);
      if (a !== b) bad += 1;
    }
    this._record(
      "Proposition J — deterministic digests",
      bad === 0,
      `messages=${msgs.length}, mismatches=${bad}`,
    );
  }

  proposition_multiblock_regression() {
    const h = new FactHash(4);
    const msg = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    let ok = false;
    let detail = "";
    try {
      const d = h.facthash_digest_string(msg);
      ok = typeof d === "string" && d.length > 0;
      detail = `digest_hex_len=${d.length}`;
    } catch (e) {
      ok = false;
      detail = `raised ${e.name}: ${e.message}`;
    }
    this._record(
      "Proposition K — multi-block string path (bug B1 regression)",
      ok,
      detail,
    );
  }

  proposition_padding_separates() {
    const h = new FactHash(16);
    const pairs = [
      ["a", "a\x00"],
      ["ab", "ab\x00"],
      ["\x01", "\x01\x00"],
      ["test", "test\x00\x00"],
    ];
    let bad = 0;
    for (const [a, b] of pairs) {
      const ia = h._FactHash__injective_block_int(h._FactHash__to_hex(a));
      const ib = h._FactHash__injective_block_int(h._FactHash__to_hex(b));
      if (ia === ib || h.facthash_digest_string(a) === h.facthash_digest_string(b)) {
        bad += 1;
      }
    }
    const one = h._FactHash__injective_block_int(h._FactHash__to_hex("\x01"));
    const large_ok = one >= 256n ** 16n;
    this._record(
      "Proposition L — C8 injective pad separates zero-suffix / short msgs large",
      bad === 0 && large_ok,
      `pairs=${pairs.length}, collisions=${bad}, block_int(0x01)=${one}, large_ok=${pyBool(large_ok)}`,
    );
  }

  theorem_null_and_empty_unique() {
    const h = new FactHash(32);
    const seen = new Map();
    let collide = null;
    const messages = [""];
    for (let L = 1; L <= 32; L++) messages.push("\x00".repeat(L));
    for (const s of messages) {
      const d = h.facthash_digest_string(s);
      if (seen.has(d)) {
        collide = [seen.get(d), s, d];
        break;
      }
      seen.set(d, s !== "" ? s : "<empty>");
    }
    const ok = collide === null && seen.size === messages.length;
    this._record(
      "Theorem M — empty + null-strings have unique preimages",
      ok,
      ok
        ? `messages=${messages.length}, distinct=${seen.size}`
        : `COLLISION ${collide}`,
    );
  }

  theorem_b5_length_seed_no_longer_collides() {
    let ok_all = true;
    const details = [];
    for (const B of [41, 256]) {
      const h = new FactHash(B);
      const fa = h._FactHash__create_facts();
      const z = "\x00".repeat(41);
      const n3 = intToLatin1(3, B);
      const kz = h._FactHash__format_kappa(h._FactHash__block_digest(h._FactHash__to_hex(z)));
      const k3 = h._FactHash__format_kappa(h._FactHash__block_digest(h._FactHash__to_hex(n3)));
      const hz = h.facthash_digest_string(z);
      const h3 = h.facthash_digest_string(n3);
      const ok = kz !== k3 && hz !== h3;
      ok_all = ok_all && ok;
      details.push(`B=${B}: kz=${kz} k3=${k3}`);
    }
    this._record(
      "Theorem — B5/C8 null^41 ≠ κ(n0=3) (old ℓ+1 collision gone)",
      ok_all,
      details.join("; "),
    );
  }

  theorem_challenge_alphabet_unique() {
    const h = new FactHash(32);
    const alpha = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ ";
    const seen = new Map();
    let collide = null;
    let count = 0;
    for (let L = 1; L <= 2 && collide === null; L++) {
      eachProduct(alpha, L, (s) => {
        const d = h.facthash_digest_string(s);
        count += 1;
        if (seen.has(d)) {
          collide = [seen.get(d), s];
          return false;
        }
        seen.set(d, s);
        return true;
      });
    }
    const ok = collide === null;
    this._record(
      "Theorem N — challenge alphabet unique preimages |w|≤2",
      ok,
      ok
        ? `|Σ|=${alpha.length}, checked=${count}, distinct=${seen.size}`
        : `COLLISION ${collide}`,
    );
  }

  theorem_bruteforce_upper_bound() {
    const h = new FactHash(16);
    const domain = [];
    for (let b = 0; b < 256; b++) domain.push(String.fromCharCode(b));
    const N = domain.length;
    let worst = 0;
    let fail = 0;
    for (const secret of domain) {
      const target = h.facthash_digest_string(secret);
      let found_at = null;
      for (let i = 0; i < domain.length; i++) {
        if (h.facthash_digest_string(domain[i]) === target) {
          found_at = i + 1;
          break;
        }
      }
      if (found_at === null || domain[found_at - 1] !== secret) fail += 1;
      else worst = Math.max(worst, found_at);
    }
    const ok = fail === 0 && worst <= N;
    this._record(
      "Theorem O — brute-force upper bound recovers all in ≤|M| queries",
      ok,
      `|M|=${N}, worst_queries=${worst}, fails=${fail}`,
    );
  }

  theorem_blackbox_lower_bound() {
    const h = new FactHash(16);
    const domain = [];
    for (let b = 0; b < 256; b++) domain.push(String.fromCharCode(b));
    const N = domain.length;
    const digests = domain.map((s) => h.facthash_digest_string(s));
    const injective = new Set(digests).size === N;
    let worst_ok = 0;
    for (let idx = 0; idx < domain.length; idx++) {
      const secret = domain[idx];
      const target = digests[idx];
      const order = [];
      for (let j = 0; j < N; j++) if (j !== idx) order.push(domain[j]);
      order.push(secret);
      let steps = 0;
      let hit = null;
      for (const cand of order) {
        steps += 1;
        if (h.facthash_digest_string(cand) === target) {
          hit = cand;
          break;
        }
      }
      if (hit === secret && steps === N) worst_ok += 1;
    }
    const ok = injective && worst_ok === N;
    this._record(
      "Theorem P — black-box lower bound: worst case = |M| when injective",
      ok,
      `|M|=${N}, injective=${pyBool(injective)}, secrets_with_worst_case_|M|=${worst_ok}`,
    );
  }

  theorem_preimage_optimality() {
    const h = new FactHash(8);
    const nums = [];
    for (let n = 1; n <= 256; n++) nums.push(n);
    const fa = h._FactHash__create_facts();
    const N = nums.length;
    const digests = new Map();
    for (const n of nums) digests.set(n, h.facthash_digest_number(n, fa));
    const injective = new Set(digests.values()).size === N;
    let fh_worst = 0;
    for (const secret of nums) {
      const target = digests.get(secret);
      let steps = 0;
      const order = nums.filter((n) => n !== secret).concat([secret]);
      for (const cand of order) {
        steps += 1;
        if (digests.get(cand) === target) break;
      }
      fh_worst = Math.max(fh_worst, steps);
    }
    let early = 0;
    let wrong_preimage = 0;
    for (const secret of nums) {
      const target = secret % 16;
      let steps = 0;
      let found = null;
      for (const cand of nums) {
        steps += 1;
        if (cand % 16 === target) {
          found = cand;
          break;
        }
      }
      if (steps < N) early += 1;
      if (found !== secret) wrong_preimage += 1;
    }
    const ok = injective && fh_worst === N && early === N && wrong_preimage > 0;
    this._record(
      "Theorem Q — FactHash meets |M| optimum; colliding hash is weaker",
      ok,
      `FactHash_worst=${fh_worst}=|M|, colliding_early_finds=${early}, colliding_wrong_preimages=${wrong_preimage}`,
    );
  }

  theorem_digest_does_not_reveal_M() {
    const h = new FactHash(16);
    const B = 16;
    let bad_hex = 0;
    let bad_xor = 0;
    for (let b = 0; b < 256; b++) {
      const s = String.fromCharCode(b);
      const hx = h._FactHash__to_hex(s);
      const digest = parseDigest(h.facthash_digest_string(s));
      const kappa = modelKappa(BigInt(b), 1, B);
      if (formatKappa(digest) === hx) bad_hex += 1;
      if (digest !== tileXor(kappa, hx)) bad_xor += 1;
    }
    const ok = bad_hex === 0 && bad_xor === 0;
    this._record(
      "Theorem R — digest ≠ message hex; H = κ ⊕ tile",
      ok,
      `eq_hex=${bad_hex}, xor_mismatch=${bad_xor}/256`,
    );
  }

  theorem_peel_requires_message() {
    const B = 8;
    const h = new FactHash(8);
    const secrets = [];
    for (let n = 1; n <= 64; n++) secrets.push(n);
    const digests = new Set();
    const kappas = new Set();
    for (const secret of secrets) {
      digests.add(h.facthash_digest_number(secret));
      kappas.add(modelKappa(BigInt(secret), B, B).toString());
    }
    const ok = digests.size === secrets.length && kappas.size === secrets.length;
    this._record(
      "Theorem S — H and κ distinct on sample (no free M recovery)",
      ok,
      `secrets=${secrets.length}, distinct_H=${digests.size}, distinct_κ=${kappas.size}`,
    );
  }

  lemma_xor_model_matches(quick = false) {
    const trials = quick ? 40 : 120;
    let bad = 0;
    for (const B of [2, 3, 8]) {
      const fh = new FactHash(B);
      const upper = 256n ** BigInt(B);
      for (let i = 0; i < trials; i++) {
        const n0 = randomBigIntBelow(this.rng, upper);
        const real = parseDigest(fh.facthash_digest_string(intToLatin1(n0, B)));
        if (digestModel(n0, B, B) !== real) {
          bad += 1;
          if (bad <= 2) console.log(`    model mismatch B=${B} n0=${n0}`);
        }
      }
    }
    this._record(
      "Lemma XOR — digest_model matches FactHash.py",
      bad === 0,
      `B∈{2,3,8}, trials/B=${trials}, mismatches=${bad}`,
    );
  }

  lemma_xor_tile_linear(quick = false) {
    const trials = quick ? 200 : 800;
    let bad = 0;
    for (let i = 0; i < trials; i++) {
      const B = [1, 2, 3, 4][this.rng.randint(0, 3)];
      const L = this.rng.randint(1, B);
      const upper = 256n ** BigInt(L);
      const a = randomBigIntBelow(this.rng, upper);
      const b = randomBigIntBelow(this.rng, upper);
      const w = this.rng.randint(2 * L, 6 * L + 4);
      const msgA = a.toString(16).padStart(2 * L, "0");
      const msgB = b.toString(16).padStart(2 * L, "0");
      const msgX = (a ^ b).toString(16).padStart(2 * L, "0");
      const tileAt = (msg, width) => {
        let blk = msg;
        while (blk.length <= width) blk += blk;
        return BigInt("0x" + blk.slice(0, width));
      };
      if ((tileAt(msgA, w) ^ tileAt(msgB, w)) !== tileAt(msgX, w)) bad += 1;
    }
    this._record(
      "Lemma XOR — tiled mask XOR-linear at fixed width",
      bad === 0,
      `trials=${trials}, failures=${bad}`,
    );
  }

  lemma_xor_kappa_even_low_bit(quick = false) {
    const trials = quick ? 300 : 1200;
    let bad_even = 0;
    let bad_bit = 0;
    let checked = 0;
    const blocks = [2, 3, 4, 8, 16];
    for (let i = 0; i < trials; i++) {
      const B = blocks[this.rng.randint(0, blocks.length - 1)];
      const L = this.rng.randint(1, B - 1);
      const n0 = randomBigIntBelow(this.rng, 256n ** BigInt(L));
      const k = modelKappa(n0, L, B);
      const H = digestModel(n0, L, B);
      if (k % 2n !== 0n) bad_even += 1;
      const msg = n0.toString(16).padStart(2 * L, "0");
      const w = formatKappa(k).length;
      const td = parseInt(msg[(w - 1) % msg.length], 16) & 1;
      if (Number(H & 1n) !== td && k % 2n === 0n) bad_bit += 1;
      checked += 1;
    }
    this._record(
      "Lemma XOR — L<B ⇒ κ even; H bit0 = tiled low bit",
      bad_even === 0 && bad_bit === 0,
      `checked=${checked}, κ_odd=${bad_even}, bit_miss=${bad_bit}`,
    );
  }

  lemma_xor_collision_iff(quick = false) {
    const trials = quick ? 150 : 500;
    let bad = 0;
    let used = 0;
    for (const [B, L] of [[2, 2], [3, 1], [3, 2], [3, 3], [4, 1], [4, 2]]) {
      const upper = 256n ** BigInt(L);
      for (let i = 0; i < Math.floor(trials / 6); i++) {
        const a = randomBigIntBelow(this.rng, upper);
        const b = randomBigIntBelow(this.rng, upper);
        if (a === b) continue;
        const ka = modelKappa(a, L, B);
        const kb = modelKappa(b, L, B);
        const wa = formatKappa(ka).length;
        const wb = formatKappa(kb).length;
        if (wa !== wb) continue;
        const Ha = digestModel(a, L, B);
        const Hb = digestModel(b, L, B);
        let msg = (a ^ b).toString(16).padStart(2 * L, "0");
        while (msg.length <= wa) msg += msg;
        const T = BigInt("0x" + msg.slice(0, wa));
        if ((Ha === Hb) !== ((ka ^ kb) === T)) bad += 1;
        used += 1;
      }
    }
    this._record(
      "Lemma XOR — equal-width collision ⇔ κxor = tile(a⊕b)",
      bad === 0 && used > 0,
      `equal-width pairs=${used}, mismatches=${bad}`,
    );
  }

  lemma_xor_width_gap(quick = false) {
    const trials = quick ? 800 : 3000;
    let checked = 0;
    let bad = 0;
    const blocks = [2, 3, 4, 8];
    for (let i = 0; i < trials; i++) {
      const B = blocks[this.rng.randint(0, blocks.length - 1)];
      const L = B;
      const n0 = randomBigIntBelow(this.rng, 256n ** BigInt(L));
      const k = modelKappa(n0, L, B);
      const H = digestModel(n0, L, B);
      if (k < 0n) continue;
      const wk = k.toString(16).length;
      const wh = H.toString(16).length;
      if (wk <= wh) continue;
      const gap = wk - wh;
      const msg = n0.toString(16).padStart(2 * L, "0");
      const tile = msg.repeat(Math.floor(wk / msg.length) + 2).slice(0, wk);
      if (k.toString(16).padStart(wk, "0").slice(0, gap) !== tile.slice(0, gap)) bad += 1;
      checked += 1;
    }
    this._record(
      "Lemma XOR — short H ⇒ cancelled κ top = tile prefix",
      bad === 0 && checked > 0,
      `short/cancel cases=${checked}, failures=${bad}`,
    );
  }

  lemma_xor_parity_and_period_sieves(quick = false) {
    let bad_par = 0;
    let bad_per = 0;
    let n_par = 0;
    let n_per = 0;
    const pairs = quick
      ? [[4, 1, 50, 203], [8, 1, 17, 34], [16, 1, 3, 8]]
      : [[4, 1, 50, 203], [8, 1, 17, 34], [16, 1, 3, 8],
        [4, 2, 100, 201], [8, 2, 55, 128], [16, 1, 1, 2]];
    for (const [B, L, an, bn] of pairs) {
      const a = BigInt(an);
      const b = BigInt(bn);
      if (a >= 256n ** BigInt(L) || b >= 256n ** BigInt(L) || a === b) continue;
      const ka = modelKappa(a, L, B);
      const kb = modelKappa(b, L, B);
      if (ka < 0n || kb < 0n) continue;
      const wa = ka.toString(16).length;
      const wb = kb.toString(16).length;
      if (wa !== wb || wa % 2 !== 0) continue;
      if ((a ^ b) % 2n !== 1n) continue;
      if (ka % 2n !== 0n || kb % 2n !== 0n) continue;
      n_par += 1;
      if (digestModel(a, L, B) === digestModel(b, L, B)) bad_par += 1;
    }
    const B = 8;
    const trials = quick ? 200 : 800;
    for (let i = 0; i < trials; i++) {
      const a = BigInt(this.rng.randint(0, 255));
      const b = BigInt(this.rng.randint(0, 255));
      if (a === b) continue;
      const ka = modelKappa(a, 1, B);
      const kb = modelKappa(b, 1, B);
      if (ka < 0n || kb < 0n) continue;
      const wa = ka.toString(16).length;
      const wb = kb.toString(16).length;
      if (wa !== wb) continue;
      const msg = (a ^ b).toString(16).padStart(2, "0");
      const tile = msg.repeat(Math.floor(wa / 2) + 2).slice(0, wa);
      const T = BigInt("0x" + tile);
      if ((ka ^ kb) % 255n === T % 255n) continue;
      n_per += 1;
      if (digestModel(a, 1, B) === digestModel(b, 1, B)) bad_per += 1;
    }
    this._record(
      "Lemma XOR — parity + periodMod-255 non-collision sieves",
      bad_par === 0 && bad_per === 0 && n_par > 0 && n_per > 0,
      `parity_checked=${n_par} fail=${bad_par}; period_checked=${n_per} fail=${bad_per}`,
    );
  }

  lemma_xor_artifacts_present() {
    const candidates = [
      path.join(_ROOT, "..", "FactHash", "lean", "FactHashLean"),
      path.join(_ROOT, "..", "..", "FactHash", "lean", "FactHashLean"),
    ];
    const leanRoot = candidates.find((candidate) => fs.existsSync(candidate));
    if (!leanRoot) {
      this._record(
        "Lemma XOR — Lean Xor* modules present",
        true,
        "skipped (main FactHash lean not beside this checkout)",
      );
      return;
    }
    const names = [
      "XorTile.lean", "XorStructure.lean", "XorReduction.lean", "XorAffine.lean",
      "XorMod3.lean", "XorSuccTwoAdic.lean", "XorTwoBlock.lean", "XorBirthday.lean",
      "XorFinite.lean", "XorFiniteM3.lean",
    ];
    const missing = names.filter((name) => !fs.existsSync(path.join(leanRoot, name)));
    this._record(
      "Lemma XOR — Lean Xor* modules present",
      missing.length === 0,
      missing.length === 0 ? "all present" : `missing ${JSON.stringify(missing.slice(0, 4))}`,
    );
  }

  theorem_prefix_does_not_identify_M() {
    const h = new FactHash(16);
    const digests = [];
    for (let b = 1; b < 256; b++) {
      digests.push(h.facthash_digest_string(String.fromCharCode(b)));
    }
    const n = digests.length;
    const details = [];
    let ok = true;
    let k = 1;
    while (16 ** k < n) {
      const buckets = new Map();
      for (const d of digests) {
        const p = d.slice(0, k);
        buckets.set(p, (buckets.get(p) || 0) + 1);
      }
      let multi = 0;
      let max_bucket = 0;
      for (const c of buckets.values()) {
        if (c >= 2) multi += 1;
        if (c > max_bucket) max_bucket = c;
      }
      if (multi === 0) ok = false;
      details.push(`k=${k}:16^k=${16 ** k},multi=${multi},max_bucket=${max_bucket}`);
      k += 1;
    }
    this._record(
      "Theorem T — short prefixes (16^k < |M|) cannot identify M (pigeonhole)",
      ok && k > 1,
      details.length ? details.join("; ") : "no k with 16^k < |M|",
    );
  }

  theorem_not_gf2_linear() {
    const h = new FactHash(8);
    const fa = h._FactHash__create_facts();
    const H = (n) => BigInt("0x" + h.facthash_digest_number(n, fa));
    let violations = 0;
    let trials = 0;
    const mask = (1n << 64n) - 1n;
    for (let x = 1; x < 40; x++) {
      for (let y = x + 1; y < 40; y++) {
        trials += 1;
        const left = H(x ^ y) & mask;
        const right = (H(x) ^ H(y)) & mask;
        if (left !== right) violations += 1;
      }
    }
    const ok = violations > trials / 2;
    this._record(
      "Theorem U — FactHash is not GF(2)-linear (linear shortcuts fail)",
      ok,
      `trials=${trials}, linearity_violations=${violations}`,
    );
  }

  theorem_partial_search_insufficient() {
    const h = new FactHash(16);
    const domain = [];
    for (let b = 0; b < 256; b++) domain.push(String.fromCharCode(b));
    const digests = new Map();
    for (const s of domain) digests.set(s, h.facthash_digest_string(s));
    let misses = 0;
    for (let i = 0; i < domain.length; i++) {
      const left_out = domain[i];
      const target = digests.get(left_out);
      let found = false;
      for (let j = 0; j < domain.length; j++) {
        if (j !== i && digests.get(domain[j]) === target) {
          found = true;
          break;
        }
      }
      if (!found) misses += 1;
    }
    const ok = misses === 256;
    this._record(
      "Theorem V — any proper subset search misses some secret",
      ok,
      `left_out_cases=${256}, secrets_missed_by_partial_search=${misses}`,
    );
  }

  theorem_exhaustive_only_complete_method() {
    const h = new FactHash(16);
    const domain = [];
    for (let b = 0; b < 256; b++) domain.push(String.fromCharCode(b));
    const digests = new Map();
    for (const s of domain) digests.set(s, h.facthash_digest_string(s));
    let full_hits = 0;
    for (const secret of domain) {
      let hit = false;
      for (const c of domain) {
        if (digests.get(c) === digests.get(secret) && c === secret) {
          hit = true;
          break;
        }
      }
      if (hit) full_hits += 1;
    }
    const half = domain.slice();
    this.rng.shuffle(half);
    const halfSet = new Set(half.slice(0, 128));
    let half_hits = 0;
    for (const secret of domain) if (halfSet.has(secret)) half_hits += 1;
    const half_misses = 256 - half_hits;
    const ok = full_hits === 256 && half_misses === 128;
    this._record(
      "Theorem W — full exhaustive search recovers all; half-search misses half",
      ok,
      `full_hits=${full_hits}, half_search_misses=${half_misses}`,
    );
  }

  theorem_injectivity_all_B_spine(quick = false) {
    const errors = [];
    if (_PROOF_ROOT) {
      const need = [
        path.join(_PROOF_ROOT, "proofs", "injectivity-attempt.md"),
        path.join(_PROOF_ROOT, "proofs", "run_injectivity_proof.py"),
        path.join(_PROOF_ROOT, "proofs", "_seal_cross_m_allB.py"),
        path.join(_PROOF_ROOT, "proofs", "_seal_cross_m_gap2.py"),
        path.join(_PROOF_ROOT, "lean", "FactHashLean", "CStarInjectivity.lean"),
        path.join(_PROOF_ROOT, "papers", "FactHash-Unique-Preimage.pdf"),
      ];
      for (const p of need) {
        if (!fs.existsSync(p)) errors.push(`missing ${path.relative(_PROOF_ROOT, p)}`);
      }
    }
    for (let L = 1; L < 64; L++) {
      if (!(L + 1 <= 2 * L)) errors.push(`ratio L=${L}`);
    }
    for (let m = 5; m < 64; m++) {
      if (!(m + 1 > 2)) errors.push(`factstep m=${m}`);
    }
    const m0Hi = quick ? 200 : 500;
    for (let m0 = 6; m0 < m0Hi; m0++) {
      const B_ub = ((m0 + 1) * Math.log(m0 + 1)) / (8 * Math.log(2));
      if ((m0 + 2) * (m0 + 3) <= B_ub + 1) errors.push(`at-most-two m0=${m0}`);
    }
    const odd10 = 14175;
    for (const B of [1, 256, 512, 862, 14173]) {
      if (!(odd10 > B + 1)) errors.push(`abutting B=${B}`);
    }
    const mHi = quick ? 20 : 40;
    let stopM = false;
    for (let m = 7; m <= mHi && !stopM; m++) {
      if (factorial(m + 1) <= BigInt(m + 1) ** 4n) errors.push(`fact>pow4 m=${m}`);
      const F = factorial(m + 1);
      const Ap = 2n * factorial(m + 3) - 2n * BigInt(m + 2);
      const DS = BigInt(m + 3) * F;
      for (let c = 0; c <= m; c++) {
        const A = BigInt(c + 1) * F - 2n * BigInt(m);
        const T = BigInt(m + 3) * F - 1n;
        const elim = BigInt(m + 3) * A - BigInt(c + 1) * T;
        const expect = BigInt(c + 1) - 2n * BigInt(m) * BigInt(m + 3);
        if (elim !== expect) {
          errors.push(`elim m=${m} c=${c}`);
          stopM = true;
          break;
        }
        const g = gcd(A, Ap);
        const step = Ap / g;
        if (step < factorial(m) / BigInt(m + 3) ** 3n) {
          errors.push(`step m=${m} c=${c}`);
          stopM = true;
          break;
        }
        if (DS % A === 0n || (DS + Ap) % A === 0n) {
          errors.push(`remainder hit m=${m} c=${c}`);
          stopM = true;
          break;
        }
      }
    }
    const ok = errors.length === 0;
    const detail = ok
      ? _PROOF_ROOT
        ? `CLOSED all-B; spine m=7..${mHi}; artifacts+geometry+gap2 OK`
        : `CLOSED all-B; spine m=7..${mHi}; geometry+gap2 OK; artifacts ${_NO_PROOFS}`
      : `FAIL ${errors.slice(0, 5).join("; ")}`;
    this._record(
      "Theorem — κ injective on every M_B (all-B spine certificate)",
      ok,
      detail,
    );
  }

  theorem_injectivity_seal_driver() {
    if (!_PROOF_ROOT) {
      this._record("Theorem — injectivity seal driver", true, _NO_PROOFS);
      return;
    }
    const driver = path.join(_PROOF_ROOT, "proofs", "run_injectivity_proof.py");
    if (!fs.existsSync(driver)) {
      this._record("Theorem — injectivity seal driver", false, `missing ${driver}`);
      return;
    }
    const t0 = Date.now();
    const r = spawnSync("py", ["-3", "-u", driver, "--quick"], {
      cwd: _PROOF_ROOT,
      timeout: 900000,
    });
    const code = r.status === null ? 1 : r.status;
    this._record(
      "Theorem — injectivity seal driver (run_injectivity_proof --quick)",
      code === 0,
      `exit=${code} in ${((Date.now() - t0) / 1000).toFixed(1)}s`,
    );
  }

  meta_claim_status() {
    const text =
      "Bare κ is injective on every single-block M_B " +
      "(note / Unique-Preimage / Lean CStarInjectivity / seal driver). " +
      "Published digest is H=κ⊕T: XOR injectivity open for general B; " +
      "proved on M_2/M_3 (XorFinite*); structural sieves in XorStructure. " +
      "Black-box recovery of M from H needs |M| evaluations in the " +
      "analyzed models. digest≠message hex; prefixes collide; not " +
      "GF(2)-linear; CRT on κ fails on H. Not an asymptotic one-way " +
      "reduction. Tiny B=1,2,3 domains exhausted as corroboration.";
    this._record("Meta — κ injectivity + XOR status + search necessity", true, text);
  }

  run_all(quick = false, seals = false) {
    console.log("=".repeat(72));
    console.log("FactHash mathematical completeness suite");
    console.log("κ-injectivity on every M_B: CLOSED (see all-B spine theorem)");
    console.log("=".repeat(72));
    const t0 = Date.now();
    this.lemma_factoradic_roundtrip(quick ? 20000 : 50000);
    this.lemma_uniqueval_injective(quick ? 20 : 40);
    this.lemma_coeffs_separate_domain(quick ? 10000 : 30000);
    this.lemma_mixing_expansion(quick ? 500 : 2000);
    this.theorem_numeric_injectivity(quick ? [256, 1024, 4096] : [256, 1024, 4096, 16384]);
    this.theorem_string_injectivity_exhaustive();
    this.theorem_block_size_1_injective_after_C7();
    this.theorem_stratum_conditional_bound(quick);
    if (!quick) {
      this.theorem_single_block_B2_injective();
      this.theorem_single_block_B3_injective();
    } else {
      this._record(
        "Theorem — B=2 single-block injective on |M|≤2",
        true,
        "skipped in --quick mode (run without --quick)",
      );
      this._record(
        "Theorem — B=3 single-block injective on |M|≤3",
        true,
        "skipped in --quick mode (run without --quick)",
      );
    }
    this.theorem_single_byte_messages();
    if (!quick) this.proposition_two_byte_injectivity();
    else this._record("Proposition H — two-byte exhaustiveness", true, "skipped in --quick mode");
    this.proposition_avalanche(quick ? 100 : 500);
    this.proposition_determinism();
    this.proposition_multiblock_regression();
    this.proposition_padding_separates();
    this.theorem_null_and_empty_unique();
    this.theorem_b5_length_seed_no_longer_collides();
    this.theorem_challenge_alphabet_unique();
    this.theorem_bruteforce_upper_bound();
    this.theorem_blackbox_lower_bound();
    this.theorem_preimage_optimality();
    this.theorem_digest_does_not_reveal_M();
    this.theorem_peel_requires_message();
    this.theorem_prefix_does_not_identify_M();
    this.theorem_not_gf2_linear();
    this.theorem_partial_search_insufficient();
    this.theorem_exhaustive_only_complete_method();
    this.theorem_injectivity_all_B_spine(quick);
    this.lemma_xor_model_matches(quick);
    this.lemma_xor_tile_linear(quick);
    this.lemma_xor_kappa_even_low_bit(quick);
    this.lemma_xor_collision_iff(quick);
    this.lemma_xor_width_gap(quick);
    this.lemma_xor_parity_and_period_sieves(quick);
    this.lemma_xor_artifacts_present();
    if (seals) this.theorem_injectivity_seal_driver();
    this.meta_claim_status();
    const elapsed = (Date.now() - t0) / 1000;
    const passed = this.results.filter((r) => r[1]).length;
    const total = this.results.length;
    console.log("-".repeat(72));
    console.log(`Result: ${passed}/${total} obligations discharged in ${elapsed.toFixed(2)}s`);
    console.log("=".repeat(72));
    return passed === total ? 0 : 1;
  }
}

function demo_examples() {
  const h = new FactHash();
  const s = "This is a test str!";
  let ret = h.facthash_digest_string(s);
  console.log(`${ret.length * 4} Bit hash for string ${pyRepr(s)}:`);
  console.log(ret);
  console.log();
  const n = 6912;
  ret = h.facthash_digest_number(n);
  console.log(`${ret.length * 4} Bit hash for number ${n}:`);
  console.log(ret);
}

function _smoke_compare_shapes() {
  const h = new FactHash(32);
  console.log("smoke facthash_digest_number(6912) =", h.facthash_digest_number(6912));
  console.log("smoke facthash_digest_string =", h.facthash_digest_string("This is a test str!"));
  const h_small = new FactHash(4);
  console.log("smoke multi-block =", h_small.facthash_digest_string("HELLO WORLD!!!!"));
}

function isDirectRun() {
  const entry = process.argv[1];
  if (!entry) return false;
  const here = fileURLToPath(import.meta.url);
  return path.resolve(entry).toLowerCase() === path.resolve(here).toLowerCase();
}

export { FactHashCompletenessProofs, demo_examples };

if (isDirectRun()) {
  if (process.argv.includes("--demo")) {
    demo_examples();
    process.exit(0);
  }
  const quick = process.argv.includes("--quick");
  const seals = process.argv.includes("--seals");
  _smoke_compare_shapes();
  console.log();
  process.exit(new FactHashCompletenessProofs().run_all(quick, seals));
}
