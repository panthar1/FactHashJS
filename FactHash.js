// FactHash.js — Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and NOTICE
//
// JavaScript port of FactHash.py. Digests are the full keystream κ as a
// lowercase hex string, same as the Python library. All mix arithmetic uses
// BigInt, which has no fixed width, so κ is the full integer (not clipped
// to 2^53 or 64 bits).
//
// Usage:
//   import { FactHash } from "./FactHash.js";
//   const h = new FactHash();
//   console.log(h.facthash_digest_string("hello"));
//
// FactHash() without `new` also works. Integer-returning helpers
// (reconstruct_from_factoradic, and the name-mangled probes below) return
// BigInt when the value can exceed Number.MAX_SAFE_INTEGER.

/** Default block size, in bytes. Python: `BLOCK_SIZE_BYTES`. */
const BLOCK_SIZE_BYTES = 256;

const HEX = new Array(256);
for (let i = 0; i < 256; i++) {
  HEX[i] = i.toString(16).padStart(2, "0");
}

/** Python: abs(n).bit_length() */
function bitLength(n) {
  n = n < 0n ? -n : n;
  if (n === 0n) return 0;
  return n.toString(2).length;
}

const ADD = 0xD1B54A32D192ED03n;
const MIX = 0xBF58476D1CE4E5B9n;
const SPREAD = 0x9E3779B97F4A7C15n;
const FINAL_TAG = 0xC13FA9A902A6328Fn;

/** Same residue as value % (2^width - 1). Width-bit limbs are added instead of dividing. */
function modMersenne(value, width) {
  const modulus = (1n << BigInt(width)) - 1n;
  const negative = value < 0n;
  let n = negative ? -value : value;
  const shift = BigInt(width);
  while (n > modulus) {
    n = (n & modulus) + (n >> shift);
  }
  if (n === modulus) n = 0n;
  if (negative && n !== 0n) n = modulus - n;
  return n;
}

function ringBits(x, y, blockSizeBytes = BLOCK_SIZE_BYTES) {
  const floor = blockSizeBytes * 16;
  return Math.max(bitLength(x), bitLength(y), floor, 1);
}

/** Python `_mix_fold(state, block_k, block_size_bytes)`. */
function mix_fold(state, block_k, blockSizeBytes = BLOCK_SIZE_BYTES) {
  const x = block_k;
  const y = state;
  const w = ringBits(x, y, blockSizeBytes);
  const xBit0 = x & 1n;
  const yBit0 = y & 1n;
  const xFactor =
    (((x ^ (y << 2n) ^ MIX) | 1n) ^
      (xBit0 << 11n) ^
      (xBit0 << 23n) ^
      (xBit0 << 41n));
  const yFactor =
    (((y ^ (x << 1n) ^ ADD) | 1n) ^
      (yBit0 << 7n) ^
      (yBit0 << 19n) ^
      (yBit0 << 37n));
  const mixed = modMersenne(
    (x + y + ADD) * xFactor * yFactor ^
      (y >> 7n) ^
      (x >> 19n) ^
      ((x * SPREAD) >> 3n),
    w
  );
  const folded =
    mixed * (((mixed ^ (x << 1n) ^ (y << 3n) ^ ADD) | 1n)) ^
    (mixed >> 17n) ^
    (x >> 11n) ^
    ((x * SPREAD) >> 5n);
  return modMersenne(folded, w);
}

/** Python `_finalize`. The result is published and is not a chaining value. */
function finalize(state, bitLengthCount, blockSizeBytes = BLOCK_SIZE_BYTES) {
  return mix_fold(state, (BigInt(bitLengthCount) << 64n) | FINAL_TAG, blockSizeBytes);
}

function toBigInt(value) {
  if (typeof value === "bigint") return value;
  if (typeof value === "number") {
    if (!Number.isFinite(value)) {
      throw new TypeError("expected an integer");
    }
    // JS numbers are exact integers only through 2^53-1. Larger values must
    // be BigInt so the digest is not computed from a rounded Number.
    const trunc = Math.trunc(value);
    if (!Number.isSafeInteger(trunc)) {
      throw new TypeError(
        "integer exceeds Number.MAX_SAFE_INTEGER (2^53-1); pass a BigInt"
      );
    }
    return BigInt(trunc);
  }
  if (typeof value === "string") {
    const t = value.trim();
    if (!/^[+-]?\d+$/.test(t)) {
      throw new TypeError(`invalid literal for int(): ${value}`);
    }
    return BigInt(t);
  }
  throw new TypeError("expected an integer");
}

function hexToBytes(h) {
  if (!h) return new Uint8Array(0);
  const len = h.length / 2;
  const out = new Uint8Array(len);
  for (let i = 0; i < len; i++) {
    const byte = parseInt(h.slice(i * 2, i * 2 + 2), 16);
    if (Number.isNaN(byte)) {
      throw new Error("non-hexadecimal number found in fromhex() arg");
    }
    out[i] = byte;
  }
  return out;
}

// Factoradic digits of n >= 0n with m places: digits[k - 1] is the coefficient
// of k!. These are the remainders of dividing by 2, 3, 4, ..., the same digits
// Python takes greedily from the top place down. Divisors are combined while
// their product is a safe integer, so one BigInt division handles several places.
function factoradicDigits(n, m) {
  const digits = new Array(m);
  let place = 1;
  while (place <= m) {
    let divisor = place + 1;
    let group = 1;
    while (place + group <= m && divisor * (place + group + 1) <= Number.MAX_SAFE_INTEGER) {
      divisor *= place + group + 1;
      group++;
    }
    const d = BigInt(divisor);
    let remainder = Number(n % d);
    n /= d;
    for (let i = 0; i < group; i++) {
      const base = place + i + 1;
      digits[place - 1 + i] = remainder % base;
      remainder = Math.floor(remainder / base);
    }
    place += group;
  }
  return digits;
}

function nodeFs() {
  const proc = globalThis.process;
  if (!proc || typeof proc.getBuiltinModule !== "function") return null;
  return proc.getBuiltinModule("fs");
}

class FactHash {
  static _FACTS_CACHE = null;
  static _FACTS_LIST_CACHE = null;

  constructor(block_size_bytes = null) {
    if (!(this instanceof FactHash)) {
      return new FactHash(block_size_bytes);
    }
    if (block_size_bytes == null) {
      this.BLOCK_SIZE_BYTES = BLOCK_SIZE_BYTES;
    } else {
      const n = Math.trunc(Number(block_size_bytes));
      if (!Number.isFinite(n)) {
        throw new TypeError("block_size_bytes must be an integer");
      }
      this.BLOCK_SIZE_BYTES = n;
    }
  }

  // ------------------------------------------------------------------
  // Internals (names match Python's _FactHash__ mangling)
  // ------------------------------------------------------------------
  _FactHash__find_coefficient(k, total) {
    return toBigInt(total) / toBigInt(k);
  }

  _FactHash__factorial_add_until_hits_total(total, fact_list = null) {
    const totalBig = toBigInt(total);
    if (totalBig <= 0n) return 0;
    const facts = fact_list == null ? this._FactHash__fact_list() : fact_list;
    let lo = 0;
    let hi = facts.length - 1;
    let ans = 0;
    while (lo <= hi) {
      const mid = Math.floor((lo + hi) / 2);
      if (facts[mid] <= totalBig) {
        ans = mid + 1;
        lo = mid + 1;
      } else {
        hi = mid - 1;
      }
    }
    return ans;
  }

  _FactHash__to_hex(s) {
    if (typeof s === "string") {
      if (s.length === 0) return "";
      const parts = new Array(s.length);
      for (let i = 0; i < s.length; i++) {
        const c = s.charCodeAt(i);
        if (c > 255) {
          throw new Error(
            "'latin-1' codec can't encode character in position " + i
          );
        }
        parts[i] = HEX[c];
      }
      return parts.join("");
    }
    if (s == null || s.length === 0) return "";
    const parts = new Array(s.length);
    for (let i = 0; i < s.length; i++) parts[i] = HEX[s[i]];
    return parts.join("");
  }

  _FactHash__create_facts() {
    // Max injective block int is < (B+1)*256^B; only need m! past that.
    // Grow the class cache if a later instance needs a larger B.
    const B = this.BLOCK_SIZE_BYTES;
    const limit = BigInt(B + 1) << BigInt(8 * B);

    let facts = FactHash._FACTS_CACHE;
    let tmp;
    let i;
    if (facts !== null) {
      if (facts[facts.length - 1] > limit) return facts;
      i = facts.length + 1;
      tmp = facts[facts.length - 1];
      facts = facts.slice();
    } else {
      facts = [];
      tmp = 1n;
      i = 1;
    }
    for (;;) {
      tmp *= BigInt(i);
      facts.push(tmp);
      if (tmp > limit) break;
      i++;
    }
    FactHash._FACTS_CACHE = facts;
    FactHash._FACTS_LIST_CACHE = facts;
    return facts;
  }

  _FactHash__fact_list() {
    this._FactHash__create_facts();
    return FactHash._FACTS_LIST_CACHE;
  }

  _FactHash__unique_val(x, y, a) {
    return (toBigInt(a) + 1n) * toBigInt(x) + toBigInt(y) + 1n;
  }

  factoradic_coefficients(n, fact_arr = null) {
    if (fact_arr == null) fact_arr = this._FactHash__create_facts();
    const fact_list = this._FactHash__fact_list();
    const nBig = toBigInt(n);
    if (nBig <= 0n) return [0, []];
    const m = this._FactHash__factorial_add_until_hits_total(nBig, fact_list);
    const coeffs = [];
    let rem = nBig;
    for (let k = m; k > 0; k--) {
      const fk = fact_arr[k - 1];
      const c = this._FactHash__find_coefficient(fk, rem);
      coeffs.push(c <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(c) : c);
      rem -= fk * c;
    }
    return [m, coeffs];
  }

  reconstruct_from_factoradic(coeffs_high_to_low) {
    const m = coeffs_high_to_low.length;
    let total = 0n;
    for (let i = 0; i < m; i++) {
      const k = m - i;
      let fk = 1n;
      for (let j = 2; j <= k; j++) fk *= BigInt(j);
      total += toBigInt(coeffs_high_to_low[i]) * fk;
    }
    return total;
  }

  _FactHash__injective_block_int(hex_str) {
    let h = String(hex_str).replaceAll("0x", "").replaceAll("L", "");
    if (h.length % 2 === 1) h = "0" + h;
    let raw = hexToBytes(h);
    const B = this.BLOCK_SIZE_BYTES;
    if (raw.length > B) raw = raw.subarray(0, B);
    const L = raw.length;
    let body;
    if (L === 0) {
      body = new Uint8Array(B > 0 ? B : 1);
      body[0] = 0x80;
    } else {
      body = new Uint8Array(B);
      body.set(raw);
    }
    const parts = new Array(body.length);
    for (let i = 0; i < body.length; i++) parts[i] = HEX[body[i]];
    const bodyInt = body.length ? BigInt("0x" + parts.join("")) : 0n;
    return (BigInt(L) << (8n * BigInt(B))) | bodyInt;
  }

  _FactHash__find_coe_hex_string(n, fact_arr) {
    return this._FactHash__format_kappa(this._FactHash__block_digest(n));
  }

  // Single-block digest as a BigInt (format with _FactHash__format_kappa later).
  _FactHash__block_digest(n) {
    n = String(n).replaceAll("0x", "").replaceAll("L", "");
    const original_hex_len = n.length;
    let coe_mult = n ? BigInt("0x" + n) : 0n;
    const tmp_n = coe_mult;
    const n_int = this._FactHash__injective_block_int(n);
    const fact_list = this._FactHash__fact_list();
    const highest_tmp_fact = this._FactHash__factorial_add_until_hits_total(n_int, fact_list);
    const digits = factoradicDigits(n_int, highest_tmp_fact);

    // Python: (coe_mult, prev) = (coe_mult * unique_val(c_k, k, m) + prev, coe_mult)
    // for k = m down to 1 from prev = 1, unique_val = c_k (m + 1) + k + 1.
    // Consecutive steps compose to the matrix [[a, b], [c, d]], applied as
    // (s, p) -> (a s + b p, c s + d p) while its entries are safe integers.
    let prev = 1n;
    let place = highest_tmp_fact;
    while (place > 0) {
      let a = 1, b = 0, c = 0, d = 1;
      while (place > 0) {
        const unique = digits[place - 1] * (highest_tmp_fact + 1) + place + 1;
        const na = a * unique + c;
        const nb = b * unique + d;
        if (na > Number.MAX_SAFE_INTEGER || nb > Number.MAX_SAFE_INTEGER) break;
        c = a;
        d = b;
        a = na;
        b = nb;
        place--;
      }
      const s = coe_mult;
      coe_mult = s * BigInt(a) + prev * BigInt(b);
      prev = s * BigInt(c) + prev * BigInt(d);
    }

    // (B5) m=0: κ = -(ℓ+1).  m≥1: κ = M0 − (2 n0 m + 1).
    if (highest_tmp_fact === 0) {
      coe_mult = -BigInt(original_hex_len + 1);
    } else {
      coe_mult = coe_mult - (2n * tmp_n * BigInt(highest_tmp_fact) + 1n);
    }
    if (!n) return coe_mult;
    const width = this._FactHash__format_kappa(coe_mult).length;
    const tiled = n.repeat(Math.floor(width / n.length) + 1).slice(0, width);
    return BigInt("0x" + tiled) ^ coe_mult;
  }

  _FactHash__format_kappa(kappa) {
    const k = toBigInt(kappa);
    if (k >= 0n) return k.toString(16);
    return "-" + (-k).toString(16);
  }

  _FactHash__parse_kappa(num) {
    num = String(num).replaceAll("0x", "").replaceAll("L", "");
    if (!num) return 0n;
    if (num.startsWith("-")) return -BigInt("0x" + num.slice(1));
    return BigInt("0x" + num);
  }

  // 2011 combiner: XOR κ with the message hex tiled to κ's hex width.
  _FactHash__do_xor_on_hex(num, blk) {
    blk = String(blk);
    if (!blk) return this._FactHash__parse_kappa(num);
    const width = String(num).length;
    while (blk.length <= width) blk = blk + blk;
    return BigInt("0x" + blk.slice(0, width)) ^ this._FactHash__parse_kappa(num);
  }

  // ------------------------------------------------------------------
  // Public digests — full κ (large integer hex), not truncated to B bytes
  // ------------------------------------------------------------------
  facthash_digest_number(input_num, fact_arr = null) {
    if (fact_arr == null) fact_arr = this._FactHash__create_facts();
    const n = toBigInt(input_num);
    if (n < 0n) {
      throw new Error("invalid literal for int() with base 16");
    }
    // A number is one block. Publish that block digest after the final mix.
    const hk = n.toString(16);
    const state = finalize(this._FactHash__block_digest(hk), 4 * hk.length, this.BLOCK_SIZE_BYTES);
    return this._FactHash__format_kappa(state);
  }

  facthash_digest_string(str_input) {
    const fact_arr = this._FactHash__create_facts();
    const BLOCK_SIZE = this.BLOCK_SIZE_BYTES * 2;
    const hex = this._FactHash__to_hex(str_input);
    const messageBits = (hex.length / 2) * 8;
    let c = hex;
    let state;
    if (c.length <= BLOCK_SIZE) {
      // One block. Its block digest takes the final mix.
      state = finalize(this._FactHash__block_digest(c), messageBits, this.BLOCK_SIZE_BYTES);
    } else {
      state = 0n;
      let first = true;
      while (c.length > 0) {
        const block = c.slice(0, BLOCK_SIZE);
        const block_k = this._FactHash__block_digest(block);
        if (first) {
          state = block_k;
          first = false;
        } else {
          state = mix_fold(state, block_k, this.BLOCK_SIZE_BYTES);
        }
        c = c.slice(BLOCK_SIZE);
      }
      state = finalize(state, messageBits, this.BLOCK_SIZE_BYTES);
    }
    return this._FactHash__format_kappa(state);
  }

  facthash_digest_file(file_input) {
    const fs = nodeFs();
    if (!fs) {
      throw new Error("facthash_digest_file requires Node.js fs");
    }
    const BLOCK_SIZE = this.BLOCK_SIZE_BYTES;
    let fd;
    try {
      fd = fs.openSync(file_input, "r");
    } catch (e) {
      return null;
    }
    try {
      const buf = Buffer.alloc(Math.max(BLOCK_SIZE, 0));
      let state = 0n;
      let blocks = 0;
      let totalBytes = 0;
      if (BLOCK_SIZE > 0) {
        for (;;) {
          const nread = fs.readSync(fd, buf, 0, BLOCK_SIZE, null);
          if (!nread) break;
          const block_k = this._FactHash__block_digest(
            this._FactHash__to_hex(buf.subarray(0, nread))
          );
          if (blocks === 0) {
            state = block_k;
          } else {
            state = mix_fold(state, block_k, this.BLOCK_SIZE_BYTES);
          }
          blocks += 1;
          totalBytes += nread;
        }
      }
      // An empty file has no block, so the value stays 0. Every other file
      // takes the final mix.
      if (blocks > 0) {
        state = finalize(state, totalBytes * 8, this.BLOCK_SIZE_BYTES);
      }
      return this._FactHash__format_kappa(state);
    } catch (e) {
      return null;
    } finally {
      try {
        fs.closeSync(fd);
      } catch (e) {
        /* already failing */
      }
    }
  }
}

export { FactHash, BLOCK_SIZE_BYTES, mix_fold, finalize };
export default FactHash;
