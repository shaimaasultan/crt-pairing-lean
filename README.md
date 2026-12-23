# Chinese Remainder Theorem Pairing

**Author:** Shaimaa Soltan

Writing and review assistance was provided by Muse.

This is the merged repository, combining the material formerly in [shaimaasultan/crt-pairing](https://github.com/shaimaasultan/crt-pairing) with the Lean formalisation in this repository.

## Contents

- `chinese-remainder-theorem-pairing.pdf` — the 87-page paper. It includes Section 13 on the odd product / jump, Appendix D on the prime staircase (Theorems 7–10), and Appendix E on the reciprocal / sum-over-product identity.
- `CRT.lean` — the full Lean formalisation, with 245 theorems and no `sorry`.
- `crt_pairing.lean` — the compiled Lean file for the CRT pairing construction.

## Description

This repository presents a Chinese Remainder Theorem (CRT) pairing construction, using CRT idempotents to pair residue data across coprime moduli. The paper develops the theory, including the odd-product/jump material in Section 13, the prime-staircase results in Appendix D (Theorems 7–10), and the reciprocal/sum-over-product material in Appendix E. The Lean files formalize the construction and its key properties.

## Compiling

The Lean code is written for Lean with Mathlib. To check it, place `CRT.lean` and `crt_pairing.lean` in a Lean project that depends on Mathlib (or open them in an editor with Lean/Mathlib set up) and compile the files; `CRT.lean` contains 245 theorems with no `sorry`, and `crt_pairing.lean` is compiled.

## Previous repository

Earlier material: https://github.com/shaimaasultan/crt-pairing
## License

© 2026 Shaimaa Soltan

This work is licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0). See the [LICENSE](LICENSE) file for the full license text.

Citation is required: please cite Shaimaa Soltan and this repository when using or redistributing this work, in accordance with the CC BY 4.0 attribution requirements.
