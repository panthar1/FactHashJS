# FactHash JavaScript Implementation

This repository contains the **JavaScript implementation** of FactHash ([paper](https://github.com/panthar1/FactHash/blob/main/papers/FactHash-Unique-Preimage.pdf)), a hashing algorithm with a tunable fixed-size input block and a digest 2× to 4× the size of the block. Its digests match the Python reference exactly. The Python reference implementation, the full details, the proofs and the Lean formalization are in the [main FactHash repository](https://github.com/panthar1/FactHash).

### FactHash Implementations

| Repository | Description |
|---|---|
| [FactHash (Python)](https://github.com/panthar1/FactHash) | Original Python implementation of FactHash, with proofs and paper |
| [FactHashJS](https://github.com/panthar1/FactHashJS) | JavaScript implementation of FactHash. |
| [FactHashJava](https://github.com/panthar1/FactHashJava) | Java implementation of FactHash. |
| [FactHashPHP](https://github.com/panthar1/FactHashPHP) | PHP implementation of FactHash. |
| [FactHashC](https://github.com/panthar1/FactHashC) | C implementation of FactHash. |
| [FactHashRust](https://github.com/panthar1/FactHashRust) | Rust implementation of FactHash. |

## Use in your project

This JavaScript library is [`FactHash.js`](FactHash.js). Import it into your application and keep [`LICENSE`](LICENSE) with redistributed copies. The default block size is 256 bytes (`BLOCK_SIZE_BYTES` at the top of `FactHash.js`); `new FactHash(blockSizeBytes)` chooses another, like Python's `FactHash(block_size_bytes=n)`. [`package.json`](package.json) sets `"type": "module"`, so the example below runs under Node.js as written.

```javascript
import { FactHash } from "./FactHash.js";

const h = new FactHash();
const bytes = new Uint8Array([0x68, 0x69]);

console.log("string:", h.facthash_digest_string("hello"));
console.log("bytes:", h.facthash_digest_string(bytes));
console.log("number:", h.facthash_digest_number(6912));
console.log("file:", h.facthash_digest_file("README.md"));
```

`facthash_digest_string` accepts a string (Latin-1, code points 0–255) or a byte array such as `Uint8Array`. Integers above `Number.MAX_SAFE_INTEGER` (`2^53 - 1`) must be passed as `BigInt`, for example `h.facthash_digest_number(10n ** 18n)`. `facthash_digest_file` reads the path with Node.js. More examples are in [`test.js`](test.js).

## Proofs

This JavaScript repository ships the test suite in [`FactHash_Tests.js`](FactHash_Tests.js): algebraic lemmas, exhaustive injectivity checks on tiny block sizes ($B \le 3$), XOR structural lemmas, and black-box search bounds. It does not prove injectivity for general $B$. For the proof papers, Lean formalization, and current proof status, visit the [main FactHash GitHub repository](https://github.com/panthar1/FactHash).

## License

**Apache License 2.0** — see [`LICENSE`](LICENSE).

The 2011 release used the GPL. The project has been **relicensed to Apache-2.0** so others can use and redistribute it more freely while keeping attribution to Bobby Kramer as the creator.

## Files

### JavaScript implementation

| File | Role |
|------|------|
| [`FactHash.js`](FactHash.js) | JavaScript implementation |
| [`test.js`](test.js) | JavaScript library usage examples |
| [`FactHash_Tests.js`](FactHash_Tests.js) | JavaScript regression tests and proof suite |
| [`package.json`](package.json) | Package entry (`"type": "module"`) |

### Other files

| File | Role |
|------|------|
| [`LICENSE`](LICENSE) | Apache License 2.0 |
| `COPYRIGHT` | Copyright and relicensing note |
| `.gitignore` | Ignores `node_modules`, environment files, caches, and build artifacts |

## Build and tests

Run the examples and the suite with Node.js:

```sh
node test.js
node FactHash_Tests.js --quick
node FactHash_Tests.js
```

`--demo` prints two short examples. `--quick` skips the largest exhaustive checks. These modes use the same default block size as the library unless a test constructs `FactHash` with another size.

## Historical version

The original 2011 sources and version history are maintained in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash).

## Challenge

**2026 challenge** (256-byte block size). Challenge and proof context are available in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash). Call the digest below `H(M)`:

```
H(M) = 29b3a12e893241d31f50f54693e3fb62cb3d7613f1669b74f79adc75125842149f55cdafc1360ecdb8e4dd2405c279208e3af0dd84d8d9bbb365c68da162423e660c463903ce501e6a958131f4027eef093129deb85c9061bfaaa4a3b1e2bfc0ade801f27e87e9a1110ccdb5bf5337d388e32de5ad4cdd0130c52fdfad2743b884109210b86d1a0da0ba1931d4c70930333e306d222d54984b59d8556e63ae7f55457427c9b6ab9eebab87240e59e6992d506a54f90f2b4201f547ccb71313575e43d58296ba75efe9fd27ce5f640d0fe99f90ef8990af13f0937993300f4eb367849010309d587bceececbcdcc803c03dc9f80ffbfd62685c0364bd1392b8879948711518ef1adfa33847ecf7011133ac4e8917a1405ead16809a7ced5d8977dfce61eaaba387653ebf2a521c42be1cb536aa0273dbb116d4c85d909adcfe833d13d5dba733fcfe40731d6b892dd0db39dc6c720c8bcaad426170439ce309c667e766fcae933f2d6b07823b8c67b219b9d841e31dae0a191325f8ef52b96da6e54aff5e983dd6a2cd44b8fce7f56d49856428e05c6f907dd2288a18aa7a2369f86edf9a7cf569e8349e93c2c521e2246a3f043c1fa50dba9ad4e0ccea73e3204e8ba25385bb91c51320b3b7be596ff3c6aa0088c91212af66d3f4af61754ff82d9d94fc351c1a92a60a7e1441e0c14e94e2da79827387e252602c27bac095f38f57ca5f269923a5a87fe6d1a53b1ef37c223861db628936dcf2262de56a9faa5bd6b7df16347fabb4dc
```

Find either:

- the original message `M` such that `new FactHash().facthash_digest_string(M) = H` under the **current** JavaScript implementation, or
- any other attack on that `H` (collision, second preimage, etc.) under the current code.

**Hint:** `M` is an ASCII string using characters found on a standard keyboard, shorter than one block.

I will also **still accept answers to the 2011 challenge** described in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash) (that digest is under the historical 2011 implementation only — digests differ from 2026).

Please notify me if you find an answer to either challenge, and I will confirm promptly.

---

Thanks.  
Bobby Kramer
