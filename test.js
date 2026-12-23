// FactHash — current examples (JavaScript)
// Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and NOTICE
//
// Each example below is independent. When this file is run directly, all of
// them run, matching test.py.
//
// Full mathematical proof suite:
//   node FactHash_Tests.js --quick
//
// Import:
//   import { FactHash } from "./FactHash.js";
//   const h = new FactHash();
//   h.facthash_digest_string("hello");

import path from "node:path";
import { fileURLToPath } from "node:url";
import { FactHash } from "./FactHash.js";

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

// ---------------------------------------------------------------------------
// 1) String digest
// ---------------------------------------------------------------------------
function example_string() {
  const h = new FactHash();
  const msg = "This is a test str!";
  const ret = h.facthash_digest_string(msg);
  console.log(`string ${pyRepr(msg)}`);
  console.log(`${ret.length * 4} Bit hash returned below:`);
  console.log(ret);
}

// ---------------------------------------------------------------------------
// 2) Single number digest
// ---------------------------------------------------------------------------
function example_nums() {
  const h = new FactHash();
  const n = 6912;
  const ret = h.facthash_digest_number(n);
  console.log(`number ${n}`);
  console.log(`${ret.length * 4} Bit hash returned below:`);
  console.log(ret);
}

// ---------------------------------------------------------------------------
// 3) File digest (needs the file on disk)
// ---------------------------------------------------------------------------
function example_file() {
  const h = new FactHash();
  const filePath = "README.md";
  const ret = h.facthash_digest_file(filePath);
  console.log(`file ${pyRepr(filePath)}`);
  console.log(`${ret.length * 4} Bit hash returned below:`);
  console.log(ret);
}

// ---------------------------------------------------------------------------
// 4) Repeated character strings: 'a', 'aa', 'aaa', ...
// ---------------------------------------------------------------------------
function example_chars() {
  const h = new FactHash();
  const limit = 20;
  let s = "a";
  console.log(`chars: 'a'.. (${limit} times)`);
  for (let i = 0; i < limit; i++) {
    console.log(h.facthash_digest_string(s));
    s = s + "a";
  }
}

// ---------------------------------------------------------------------------
// 5) Consecutive numbers: 1, 2, 3, ...
// ---------------------------------------------------------------------------
function example_num_range() {
  const h = new FactHash();
  const limit = 20;
  console.log(`nums: 1..${limit}`);
  for (let i = 1; i <= limit; i++) {
    console.log(i, h.facthash_digest_number(i));
  }
}

function isDirectRun() {
  const entry = process.argv[1];
  if (!entry) return false;
  const here = fileURLToPath(import.meta.url);
  return path.resolve(entry).toLowerCase() === path.resolve(here).toLowerCase();
}

export {
  example_string,
  example_nums,
  example_file,
  example_chars,
  example_num_range,
};

if (isDirectRun()) {
  example_string();
  example_nums();
  example_file();
  example_chars();
  example_num_range();
}
