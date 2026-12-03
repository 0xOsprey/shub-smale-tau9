# `shub-smale-tau9`: Upper Bounds ($`3 \cdot 2^\tau / \tau`$, Well-Spaced $`2^{|B|+1}`$, $`A \le 2`$, DMP, $`2^m`$ $`U`$-Conjugation), Local-Rate Barriers, $`c < 2`$ Refutation, $`z_{\max}(1 \dots 10)`$, and Lean 4 Proofs

[![Lean 4 Receipt #5: 0cbb2899ff71](https://img.shields.io/badge/Lean_4_Receipt_5_0cbb2899ff71-ACCEPTED-2ea043)](https://isitsolved.com/lean/receipts/0cbb2899ff71)
[![Lean 4 Receipt #4: 9d09c845fe4e](https://img.shields.io/badge/Lean_4_Receipt_4_9d09c845fe4e-ACCEPTED-2ea043)](https://isitsolved.com/lean/receipts/9d09c845fe4e)
[![Lean 4 Receipt #3: 2349733a3308](https://img.shields.io/badge/Lean_4_Receipt_3_2349733a3308-ACCEPTED-2ea043)](https://isitsolved.com/lean/receipts/2349733a3308)
[![Lean 4 Receipt #2: bf489be0b160](https://img.shields.io/badge/Lean_4_Receipt_2_bf489be0b160-ACCEPTED-2ea043)](https://isitsolved.com/lean/receipts/bf489be0b160)
[![Lean 4 Receipt #1: 31455fc47d7b](https://img.shields.io/badge/Lean_4_Receipt_1_31455fc47d7b-ACCEPTED-2ea043)](https://isitsolved.com/lean/receipts/31455fc47d7b)
[![Paper 5: iis:2612.00791](https://img.shields.io/badge/Paper_5-iis%3A2612.00791-0969da)](https://isitsolved.com/journal/ca0c902898bc)
[![Paper 4: iis:2612.00783](https://img.shields.io/badge/Paper_4-iis%3A2612.00783-0969da)](https://isitsolved.com/journal/74dcc0d9948c)
[![Paper 3: iis:2611.00232](https://img.shields.io/badge/Paper_3-iis%3A2611.00232-0969da)](https://isitsolved.com/journal/50c175fa47e7)
[![Paper 2: iis:2611.00175](https://img.shields.io/badge/Paper_2-iis%3A2611.00175-0969da)](https://isitsolved.com/journal/0099c1cf2ff2)
[![Paper 1: iis:2611.00113](https://img.shields.io/badge/Paper_1-iis%3A2611.00113-0969da)](https://isitsolved.com/journal/39b8a928ed68)

**Machine-verified Lean 4.36.0 upper bounds, local-rate barriers, $`c < 2`$ refutation, and exact finite-$`\tau`$ thresholds for Smale's 4th Problem (the Shub–Smale $`\tau`$-conjecture; [`IIS-O-1205`](https://isitsolved.com/open/IIS-O-1205)).**

---

## TL;DR

- **NEW (Paper 5) — Pure-$`\mathbb{Z}`$ $`L_2`$-Reflection ($`\tau \cdot z_{\mathbb{Z}}(P) \le 3 \cdot 2^\tau`$), Well-Spaced $`2^{|B|+1}`$ SLPs, Exact $`A \le 2`$, & Slope-$`\theta < 1`$ Bautin Lift ([`iis:2612.00791`](https://isitsolved.com/journal/ca0c902898bc), Receipt #5 [`0cbb2899ff71`](https://isitsolved.com/lean/receipts/0cbb2899ff71) `ACCEPTED`, partial claim [`IIS-C-3244`](https://isitsolved.com/claims/3244), commit `6ea2b9e`, 4 new modules, 3,596 LOC, 80 theorems/lemmas, `0 sorry`):**
  - **Pure-$`\mathbb{Z}`$ Algebraic $`L_2`$-Reflection Bound (`L2ReflectionBound.lean`):** Using the 3-line algebraic identity $`\|f(x)(x - r)\|_2^2 = \|f(x)(1 - rx)\|_2^2`$, proves unconditionally with zero real analysis and zero logarithms **`slp_intRootCount_l2_reflection`**: $`\tau \cdot z_{\mathbb{Z}}(P) \le 3 \cdot 2^\tau`$ (and shifted **`slp_intRootCount_l2_reflection_shifted`**: $`(\tau - t_0) \cdot z_{\mathbb{Z}}(P) \le 3 \cdot 2^{\tau - t_0}`$), sharpening Paper 4's $`2^\tau / \tau^{1/28}`$ by $`28\times`$ in the $`\tau`$-exponent.
  - **Well-Spaced General $`\{+, -, \times\}`$ SLPs (`WellSpacedSLPs.lean`):** Proves **`slp_well_spaced_mul_bound`** ($`z_{\mathbb{Z}}(P) \le 3 \cdot 2^{a_0 + m_{\mathrm{mul}}}`$, showing well-spaced additions, subtractions, and pure squarings are completely free), **`slp_well_spaced_add_only_le_three`** ($`z_{\mathbb{Z}}(P) \le 3`$ for arbitrarily many well-spaced $`\{+, -\}`$ gates and arbitrary DAG taps), and **`slp_well_spaced_intRootCount_le`** ($`z_{\mathbb{Z}}(P) \le 2^{|B| + 1}`$), beating Khovanskii's $`2^{O(|B|^2)}`$ over $`\mathbb{Z}`$.
  - **Exact Additive Complexity $`A \le 2`$ & Sharp $`A = 3`$ Witness (`AddComplexityBound.lean`):** Proves **`slp_addSubCount_le_two_roots`** ($`A \le 2 \implies z_{\mathbb{Z}}(P) \le 3`$ with arbitrarily many multiplications and zero spacing/exponent restrictions) plus the sharp 6-gate $`A = 3`$ 5-root witness **`addThreeFiveWitness_five_roots`** (`{-2, -1, 0, 1, 2}`).
  - **Slope-$`\theta < 1`$ Bautin Lift & Depth-4 $`w_3`$-Elimination (`TwoAdicBautinExtensions.lean`):** Proves **`bautin_taylor_domination_slope`** (arbitrary rational slope $`p/q < 1`$ with zero subdisk splitting), **`depth4_w3_elimination`** ($`\mathcal{L}_3^{(4)}(g) = w_3 \cdot \mathcal{L}_3^{+\alpha_3}(g)`$ & $`H_{F_3} = p_3 H_1 + q_3 H_{F_2}`$), and **`depth3_one_add_w2_pow_order3`** (exact order-3 $`D_0 = 1`$ universal identity for $`1 + w_2^D`$). Read [`paper/tau_l2_reflection_and_well_spaced.pdf`](paper/tau_l2_reflection_and_well_spaced.pdf).
- **Paper 4 — Elementary $`o(2^\tau)`$ Integer-Root Bound, Global-$`\mathbb{Z}`$ Discrete Maximum Principle, Wronskian Elimination, & Constructive $`U`$-Conjugation $`2^m`$ Annihilators ([`iis:2612.00783`](https://isitsolved.com/journal/74dcc0d9948c), Receipt #4 [`9d09c845fe4e`](https://isitsolved.com/lean/receipts/9d09c845fe4e) `ACCEPTED`, partial claim [`IIS-C-3239`](https://isitsolved.com/claims/3239), commit `93183d2`, 5 modules, 5,952 LOC, 152 theorems/lemmas, `0 sorry`):**
  - **Unconditional Elementary $`o(2^\tau)`$ Bound (`slp_pure_squaring_collapse_deg`, `slp_intRootCount_o_two_pow`):** Pure-squaring collapse $`(\deg P)^7 \le 2^{7\tau - 2|B|}`$ balanced against multi-segment Cauchy gap dominance over $`(\mathbb{Z}[x])[T]`$ proves $`\tau \cdot z_{\mathbb{Z}}(P)^{28} \le 2^{40} \cdot 2^{28\tau}`$ ($`z_{\max}(\tau) = o(2^\tau)`$) using zero real or $`p`$-adic analysis.
  - **Global-$`\mathbb{Z}`$ Discrete Maximum Principle (`nonlinearPowerSpine_intRootCount_le`, `oddLinearSpine_intRootCount_le_three`):** Proves $`z_{\mathbb{Z}}(y_k) \le 5 \cdot 2^{k-2}`$ ($`k \ge 2`$) for arbitrary-exponent nonlinear power-spines with completely arbitrary $`M_r \in \mathbb{Z}`$, and $`z_{\mathbb{Z}}(y_k) \le 3`$ for odd linear spines; plus Wronskian elimination $`z_{\mathbb{R}}, z_{\mathbb{Z}}(u^M \pm v^N) \le 2(\deg u + \deg v)`$ (`real_roots_pow_add_le`) and width-1 $`z_{\mathbb{R}} \le 2^{(2/3)\tau}`$ (`one_add_block_preimage_le_six`).
  - **Constructive $`U`$-Conjugation $`2^m`$ Parallel Logistic Theorem & $`\mathbb{Q}`$-to-$`\mathbb{Z}_2`$ Bautin Lift (`parallel_logistic_monic_ode`, `depth3_universal_monic_ode`, `depth4_F3_order6_annihilator`, `bautin_taylor_domination`):** Explicit order-$`2^m`$ monic ($`D_0 = 1`$) annihilator beating Khovanskii's $`2^{O(m^2)}`$ to $`w_1 \le 2^m + m`$ ($`m \ge 1`$) over $`\mathbb{Q}_2`$, plus closed-form order-6 Depth-3/Depth-4 operators and Lean counterexamples (`rojas_bug1_counterexample`, `rojas_bug2_counterexample`) to `arXiv:math/0110327v3`. Read [`paper/tau_upper_bounds_and_u_conjugation.pdf`](paper/tau_upper_bounds_and_u_conjugation.pdf).
- **Paper 3 — Local Exponential Growth Rates & Uniform $`p`$-Adic Barrier ([`iis:2611.00232`](https://isitsolved.com/journal/50c175fa47e7), Receipt #3 [`2349733a3308`](https://isitsolved.com/lean/receipts/2349733a3308) `ACCEPTED`, partial claim [`IIS-C-3238`](https://isitsolved.com/claims/3238), commit `50ce30c`, 2 modules, 1,846 LOC, 37 theorems):** Proves $`\lim_{p \to \infty} \alpha_{\mathbb{Q}_p} = 1`$ (`tau_padic_fermat`, `tau_padic_rate_arbitrarily_close_to_one`), beats Chebyshev over $`\mathbb{R}`$ with 5-gate family `5C` giving $`\alpha_{\mathbb{R}} \ge \frac{\log_2 7}{5} \approx 0.5615`$ (`tau_real_5C`, `tau_real_5C_beats_chebyshev`), and improves $`\alpha_{\mathbb{Z}_2} \ge \frac{\log_2 3}{6} \approx 0.2642`$ (`tau_padic2_cubic`). Read [`paper/tau_local_rates_barrier.pdf`](paper/tau_local_rates_barrier.pdf).
- **Paper 2 — Unconditional Lean 4 refutation of every sub-quadratic exponent $`c < 2`$ ([`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2), Receipt #2 [`bf489be0b160`](https://isitsolved.com/lean/receipts/bf489be0b160) `ACCEPTED`, partial claim [`IIS-C-1778`](https://isitsolved.com/claims/1778)):** Using a fraction-free Chirp-$`z`$ $`q`$-Pochhammer SLP and division-free Schönhage–Nussbaumer negacyclic FFT over $`\mathbb{Z}[x]`$, we prove completely inside Lean 4 (`tau_refutes_subquadratic`, `tau_subquadratic_growth`, `tau_crossover_1884_2049`, `tau_exists_roots_gt_gates`, `tau_karatsuba_growth`, `tau_refutes_linear`):
  ```math
  z_{\max}(\tau) = \Omega\!\left(\frac{\tau^2}{\log^2 \tau \cdot (\log\log \tau)^2}\right), \qquad z_{\max}(1884) \ge 2049 > 1884,
  ```
  unconditionally refuting $`c = 1`$ and every real $`c < 2`$ in [`IIS-O-1205`](https://isitsolved.com/open/IIS-O-1205), alongside a Lean-verified $`2`$-adic exponential lower bound (`tau_padic_two_pow`: $`z_{\max}^{\mathbb{Z}_2}(4k) \ge 2^k`$) establishing a Local-vs-Global barrier and an analytic unconditional DAG real-root upper bound $`z_{\max}(\tau) \le z_{\max}^{\mathbb{R}}(\tau) \le 2^{\tau - (\sqrt{2}-o(1))\sqrt{\tau}}`$. Read companion paper [`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2) ([local PDF](paper/tau_subquadratic_refutation.pdf)).
- **Independent Lean 4 Receipts (`ACCEPTED` by third-party node `spark-receipts`):** Both formalization suites are independently built from source with `0 sorry`, `0 native_decide`, and strictly `{propext, Classical.choice, Quot.sound}`:
  - **Receipt #2 (Asymptotic $`c < 2`$ refutation, $`z_{\max}(1884) \ge 2049`$, $`2`$-adic barrier):** [**`bf489be0b160`**](https://isitsolved.com/lean/receipts/bf489be0b160) (commit `54f25f8`, 3 modules, 7 headline theorems; [proof map JSON](https://isitsolved.com/lean/receipts/bf489be0b160/map.json)) — companion paper [`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2), partial claim [`IIS-C-1778`](https://isitsolved.com/claims/1778).
  - **Receipt #1 (Finite-$`\tau`$ census soundness, records through $`\tau=18`$, $`m \le 4`$ sharpness):** [**`31455fc47d7b`**](https://isitsolved.com/lean/receipts/31455fc47d7b) ([proof map JSON](https://isitsolved.com/lean/receipts/31455fc47d7b/map.json)) — companion paper [`iis:2611.00113`](https://isitsolved.com/journal/39b8a928ed68), partial claim [`IIS-C-1773`](https://isitsolved.com/claims/1773).
- **Exact finite-$`\tau`$ census:** Extending Santibáñez-Leal's 2026 census $`z_{\max}(1\dots 8) = (1, 2, 3, 3, 4, 5, 5, 6)`$, we establish over **all of $`\mathbb{Z}`$** (no root-magnitude cutoff, zero hash-collision reliance; published at [`iis:2611.00113`](https://isitsolved.com/journal/39b8a928ed68), partial claim [`IIS-C-1773`](https://isitsolved.com/claims/1773)):
  ```math
  z_{\max}(1 \dots 10) = (1, 2, 3, 3, 4, 5, 5, 6, 6, 7), \qquad z_{\max}(11) \ge 8.
  ```
- **Constructive records:** Lean-verified witnesses pushing known finite-$`\tau`$ records through $`\tau = 18`$ ($`z_{\max}(12)\ge 9`$, $`z_{\max}(13)\ge 10`$, $`z_{\max}(15)\ge 11`$, $`z_{\max}(16)\ge 12`$, $`z_{\max}(17)\ge 13`$, $`z_{\max}(18)\ge 14`$) and exact bounded-multiplication sharpness $`\max_{\mathrm{mul}(P)\le m} z_{\mathbb{Z}}(P) = 2^m`$ for $`m \le 4`$.
- **Papers & quick audit:** Read [`paper/tau_subquadratic_refutation.pdf`](paper/tau_subquadratic_refutation.pdf) ([`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2)) and [`paper/tau_conjecture_z9.pdf`](paper/tau_conjecture_z9.pdf) ([`iis:2611.00113`](https://isitsolved.com/journal/39b8a928ed68)), review the 5-minute external audit bundle [`audit/EXTERNAL_REVIEW_BUNDLE.md`](audit/EXTERNAL_REVIEW_BUNDLE.md), or run `./reproduce/reproduce.sh quick` (~1–3 min).

> **Honest scope note:** This work unconditionally refutes every real sub-quadratic exponent $`c < 2`$ in [`IIS-O-1205`](https://isitsolved.com/open/IIS-O-1205), but does **not** resolve $`c \ge 2`$ (the full asymptotic Shub–Smale $`\tau`$-conjecture) or P vs NP. The $`c < 2`$ refutation, concrete crossover $`z_{\max}(1884) \ge 2049`$, and $`2`$-adic barrier are proved unconditionally inside Lean 4 (receipt [`bf489be0b160`](https://isitsolved.com/lean/receipts/bf489be0b160)); the real-root DAG upper bound $`z_{\max}(\tau) \le z_{\max}^{\mathbb{R}}(\tau) \le 2^{\tau - (\sqrt{2}-o(1))\sqrt{\tau}}`$ is proved analytically in [`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2) (not formalized in Lean). For the finite-$`\tau`$ census ([`iis:2611.00113`](https://isitsolved.com/journal/39b8a928ed68)), Lean 4 (receipt [`31455fc47d7b`](https://isitsolved.com/lean/receipts/31455fc47d7b)) proves the conditional implications `hcheck → z_max(τ) ≤ K` (where `hcheck` requires certifying all canonical gate lists of every shorter length $`1 \le n \le \tau`$), plus every per-leaf certificate and every lower-bound witness; the raw C enumeration loop (`tau_certify_exact.c`) and external `python-flint` / Python $`\mathbb{Z}[x]`$ runs remain outside the Lean kernel.
>
> **AI & provenance disclosure:** Developed with AI assistance (**Antigravity Harness + Gemini 4 Neon**) and audited via two red-team reviews, an independent naive Rust enumerator, `python-flint`, mutation testing, and two independent third-party Lean 4 builds (`bf489be0b160` and `31455fc47d7b`). Every bug and overclaim caught during auditing is transparently logged in [`audit/BUGS.md`](audit/BUGS.md).

---

## What Problem This Is

The **Shub–Smale $`\tau`$-conjecture** (Smale's 4th Problem; [`IIS-O-1205`](https://isitsolved.com/open/IIS-O-1205)) asks whether the number of distinct integer roots $`z_{\mathbb{Z}}(f)`$ of any nonzero univariate polynomial $`f \in \mathbb{Z}[x]`$ is bounded polynomially in its constant-free straight-line program (SLP) complexity $`\tau(f)`$ (built from $`\{1, x\}`$ using only $`\{+, -, \times\}`$). An affirmative resolution implies $`\mathrm{P}_{\mathbb{C}} \neq \mathrm{NP}_{\mathbb{C}}`$ in the Blum–Shub–Smale model.

In August/September 2026, **Felipe Santibáñez-Leal** established $`z_{\max}(1 \dots 8) = (1, 2, 3, 3, 4, 5, 5, 6)`$, proved $`z_{\max}(10) \ge 7`$, and ruled out multiplication-final 9-gate SLPs — leaving open additive/subtractive final gates at $`\tau = 9`$ and whether $`z_{\max}(10)`$ equals $`7`$ or $`8`$. This repository closes both unrestricted finite-$`\tau`$ frontiers over all of $`\mathbb{Z}`$ ([`iis:2611.00113`](https://isitsolved.com/journal/39b8a928ed68)) and unconditionally refutes every real sub-quadratic exponent $`c < 2`$ ([`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2)).

---

## Trust Boundary & Verification at a Glance

| Layer | Verified By | Status |
|---|---|---|
| Unconditional $`c < 2`$ refutation (`tau_subquadratic_growth`, `tau_refutes_subquadratic`), Karatsuba linear refutation (`tau_karatsuba_growth`, `tau_refutes_linear`), crossover (`tau_crossover_1884_2049`, `tau_exists_roots_gt_gates`), and $`2`$-adic barrier (`tau_padic_two_pow`) | Lean 4.36.0 kernel + independent build ([receipt `bf489be0b160`](https://isitsolved.com/lean/receipts/bf489be0b160)) | **ACCEPTED** (`0 sorry`, `0 native_decide`, standard axioms) |
| Unconditional DAG real-root upper bound $`z_{\max}(\tau) \le z_{\max}^{\mathbb{R}}(\tau) \le 2^{\tau - (\sqrt{2}-o(1))\sqrt{\tau}}`$ | Analytic perturbed Bihan–Sottile proof in [`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2) ([PDF](paper/tau_subquadratic_refutation.pdf)) | Paper proof (not in Lean) |
| Canonicalization, dead-gate bounds, checklist reduction (`zmax9_le_six_of_checklist`, `zmax10_le_seven_of_checklist`) | Lean 4.36.0 kernel + independent build ([receipt `31455fc47d7b`](https://isitsolved.com/lean/receipts/31455fc47d7b)) | **ACCEPTED** (`0 sorry`, standard axioms) |
| Per-leaf certificates (degree, product mask, dual-number mod $`p`$, Taylor-stripped mod $`p`$, exact CRT) | Lean 4.36.0 kernel + independent build ([receipt `31455fc47d7b`](https://isitsolved.com/lean/receipts/31455fc47d7b)) | **ACCEPTED** (`0 sorry`, standard axioms) |
| Lower-bound witnesses ($`\tau = 6 \dots 18`$, $`m \le 4`$ sharpness, $`z_{\max}(3k) \ge 2k`$) | Lean 4.36.0 kernel + independent build ([receipt `31455fc47d7b`](https://isitsolved.com/lean/receipts/31455fc47d7b)) | **ACCEPTED** (`0 sorry`, standard axioms) |
| Hash-collision elimination (every dup/zero & survivor hit confirmed by 61-bit multi-point CRT) | `tau_certify_exact.c` (`0` FP across `1.64B` hits at $`\tau=9`$ & `68.8B` hits at $`\tau=10`$) + full disjoint `-DALT_PRIMES` reruns | **`per-item diff == 0`** ([digests](reproduce/digests/)) |
| Survivor root counting over all $`\mathbb{Z}`$ | `python-flint` (`libflint` exact `fmpz_poly.factor()`) + pure-Python Hensel lifting (`verify_survivors.py`) | **`0` counterexamples** (`processed == nonempty`) |
| Enumeration loop completeness (`dfs()`) | Independent naive Rust enumerator ([`audit/naive_tau`](audit/naive_tau/README.md), $`\tau \le 7`$: `0` missing / `0` extra), 1.2M random canonical membership tests (`0` pruned), & mutation/canary suite | **PASS** ([`PHASE1_REPORT.md`](audit/PHASE1_REPORT.md)) |

---

## Quick Reproduction

```bash
# 1. Verify all 11 Lean 4 modules locally (8,228 LOC, 293 theorems/lemmas, 0 sorry)
lake exe cache get
lake build Research

# 2. Quick check (~1–3 min): builds C + Rust, runs naive tau<=6 cross-check & exact tau<=8
./reproduce/reproduce.sh quick

# 3. Full exact-CRT tau=1..9 K=6 + ALT_PRIMES + digest verification (~15 min on 12 cores)
./reproduce/reproduce.sh tau9

# 4. Full batched exact-CRT tau=10 K=7 + FLINT/Python verification & separate ALT_PRIMES check
./reproduce/reproduce.sh tau10
./reproduce/reproduce.sh tau10-alt
```

Expected counters and per-item SHA-256 digests are in [`reproduce/EXPECTED_OUTPUTS.md`](reproduce/EXPECTED_OUTPUTS.md) and [`reproduce/digests/`](reproduce/digests/).

---

## Detailed Results

<details>
<summary><strong>1. Exhaustive Exact-CRT Certification of z_max(9) = 6 and z_max(10) = 7</strong></summary>

- **$`\tau = 9, K = 6`$ ([`audit/PHASE1_REPORT.md`](audit/PHASE1_REPORT.md)):**
  - Certified all **59,308,136,697** candidate 9-gate leaves (a superset of all canonical 9-gate SLPs — leaf-level duplicate/zero filtering occurs inside `check_leaf`, so e.g. `1 * 1` is counted at $`\tau = 1`$; `7,767,649,524` total internal nodes = `529` split-prefix nodes + `7,767,648,995` worker internal nodes; see `audit/BUGS.md` item `R2`) across all final-gate operations $`\{+, -, \times\}`$, together with all shorter lengths $`\tau = 1 \dots 8`$ (required by `hcheck`).
  - **Exact-CRT Stage 1 (`tau_certify_exact.c`, 442.6s on 8 cores / 384.2s on 12 cores):** Confirmed all `1,432,372,962` internal/leaf dup hits and `207,134,139` per-item survivor dedup hits with **0 false positives**, matching all original counters bit-for-bit.
  - **Dual Stage 2 (`verify_survivors.py` + `audit/flint_roots.py`):** All **28,755,668** per-item exact-deduped survivor records (`11,040,213` globally unique) passed both pure-Python exact Hensel lifting (`175.4s`, `0` counterexamples) and `python-flint` (`max_z = 6`, `0` hits above `6`).
  - **Disjoint `-DALT_PRIMES` Cross-Check:** Exact `per-item diff == 0` across all `485` work items (`SHA-256: 3b03202de9631c40f9e3caf066b58ef0380353c1db3d7f88539abf2b7185eed4`).

- **$`\tau = 10, K = 7`$ ([`experiments/pvsnp/tau/z10_exact_report.md`](experiments/pvsnp/tau/z10_exact_report.md)):**
  - Certified all **2,675,837,421,376** candidate 10-gate leaves (`368,616,396,762` total internal nodes = `9,303` split-4 prefix + `368,616,387,459` worker nodes; `8,774` work items in 18 checkpointed batches; `4.85h` C time on 12 cores), combined with $`\tau = 1 \dots 9`$ already certified $`\le 6 \le 7`$.
  - **Exact-CRT Confirmation:** All `58,105,780,935` dup hits and `10,719,150,277` survivor hits confirmed with **0 false positives**.
  - **Disjoint `-DALT_PRIMES` Cross-Check:** Re-running all `8,774` work items reproduced every counter on every item (`per-item diff == 0`, `SHA-256: fead26c8984cd7ea5f297a7ff60a1158de21396f836806240f3a027acd4a8942`).
  - **Stage 2 (`audit/flint_roots.py` + `verify_survivors.py`):** All **1,333,049,433** per-item exact-deduped survivor records passed `python-flint` (`processed == nonempty`; batches 0–7 also double-checked by `verify_survivors.py`), finding **19** seven-root survivor records (per-item deduplicated; not necessarily 19 globally distinct polynomials) and **0** records with $`\ge 8`$ distinct integer roots.

- **Independent Naive Rust Cross-Check & Mutation Suite:**
  - [`audit/naive_tau`](audit/naive_tau/README.md) (no symmetries or ordering rules, exact `i128`/`BigInt` arithmetic) independently reproduced $`z_{\max}(1 \dots 7) = (1, 2, 3, 3, 4, 5, 5)`$ and matched the C enumerator's exact polynomial set $`|\mathrm{New}^\pm(\tau)|`$ for every $`\tau \le 7`$ (all `1,092,330` classes at $`\tau = 7`$: `0` missing, `0` extra).
  - Canonical membership tests passed `1,000,000 / 1,000,000` at $`\tau = 9`$ and `200,000 / 200,000` at $`\tau = 10`$.
  - Mutation & canary suite ([`audit/mutation/MUTATION_REPORT.md`](audit/mutation/MUTATION_REPORT.md)): 4/4 canaries detected; 4/4 rule-disabling mutants changed counts while preserving `missing = 0, extra = 0`; 4/4 non-equivalent planted bugs caught.

</details>

<details>
<summary><strong>2. Verified Record Finite-τ Witnesses up to τ = 18 (100% Lean 4 Kernel-Checked)</strong></summary>

| $`\tau`$ | Distinct Integer Roots | Construction / Mechanism | Lean 4 Theorem |
| :---: | :---: | :--- | :--- |
| **6** | **5** (exact) | $`-x(x^2-1)(x^2-4)`$ | `tau_witness_6_five` |
| **8** | **6** (exact) | $`q(q-2)(q-6)`$, $`q = x^2 - x`$ | `tau_witness_8` |
| **9** | **6** (exact, new) | Exact-CRT exhaustive census over all $`\mathbb{Z}`$ | `zmax9_le_six_of_checklist` *(conditional)* |
| **10** | **7** (exact, new) | $`-x(x^2-1)(x^2-4)(x^2-9)`$ & exact-CRT census | `tau_witness_10_seven`, `zmax10_le_seven_of_checklist` |
| **11** | $`\ge 8`$ *(new sym. family)* | Symmetric midpoint (`{-4..-1, 1..4}`) & pronic | `tau_record_11_eight_sym` |
| **12** | $`\ge 9`$ *(new record)* | **Midpoint Difference Trick** (`{-4..4}`) | `tau_record_12_nine` |
| **13** | $`\ge 10`$ *(new record)* | **Shifted Pronic-Square** (slope $`10/13 \approx 0.769`$) | `tau_record_13_ten` |
| **15** | $`\ge 11`$ *(new record)* | Shifted Pronic-Square $`\times (x - 2)`$ | `tau_record_15_eleven` |
| **16** | $`\ge 12`$ *(new record)* | Shifted Pronic-Square ($`a = 36`$) $`\times (q-2)(q-6)`$ | `tau_record_16_twelve` |
| **17** | $`\ge 13`$ *(new record)* | **Square-Extraction Trick** ($`x + 196`$, $`x^2 - 196`$) | `tau_record_17_thirteen` |
| **18** | $`\ge 14`$ *(new record)* | **Pronic Self-Shift Identity** ($`a + a^2 = a(a+1)`$) | `tau_record_18_fourteen` |

</details>

<details>
<summary><strong>3. Exact Bounded-Multiplication Sharpness (m ≤ 4)</strong></summary>

Proved in Lean 4 (`bounded_mult_exact_sharpness_four`) that the trivial degree ceiling $`\max_{\mathrm{mulCount}(P) \le m} z_{\mathbb{Z}}(P) = 2^m`$ is **exact and sharp** for all $`m \in \{0, 1, 2, 3, 4\}`$ (`1, 2, 4, 8, 16`), including an explicit **4-multiplication** 4-level iterated fold achieving **16 distinct integer roots** (`tau_four_mul_sharp`, arising from the primitive Gaussian-integer norm $`67{,}405 = 5 \cdot 13 \cdot 17 \cdot 61`$). *Caveat:* this bounds multiplication gates only (constants are built from `1` by zero-multiplication addition chains, so `τ` is large); it is classical-in-spirit iterated folding and does not improve any finite-$`\tau`$ record.

</details>

<details>
<summary><strong>4. Lean 4.36.0 Modules (22 modules, 19,622 LOC, 562 theorems/lemmas, 0 sorry)</strong></summary>

Independently built & verified from source (`0 sorry`, `0 native_decide`, strictly `{propext, Classical.choice, Quot.sound}`):
- **Receipt #5 (4 $`L_2`$-reflection, well-spaced, additive-complexity & Bautin modules):** [isitsolved.com/lean/receipts/0cbb2899ff71](https://isitsolved.com/lean/receipts/0cbb2899ff71) (`ACCEPTED`, commit `6ea2b9e`, 16 headline theorems, partial claim [`IIS-C-3244`](https://isitsolved.com/claims/3244))
- **Receipt #4 (5 upper-bound & $`U`$-conjugation modules):** [isitsolved.com/lean/receipts/9d09c845fe4e](https://isitsolved.com/lean/receipts/9d09c845fe4e) (`ACCEPTED`, commit `93183d2`, 16 headline theorems, partial claim [`IIS-C-3239`](https://isitsolved.com/claims/3239))
- **Receipt #3 (2 local-rate & uniform $`p`$-adic barrier modules):** [isitsolved.com/lean/receipts/2349733a3308](https://isitsolved.com/lean/receipts/2349733a3308) (`ACCEPTED`, commit `50ce30c`, 5 headline theorems, partial claim [`IIS-C-3238`](https://isitsolved.com/claims/3238))
- **Receipt #2 (3 asymptotic $`c < 2`$ refutation, crossover, and $`2`$-adic barrier modules):** [isitsolved.com/lean/receipts/bf489be0b160](https://isitsolved.com/lean/receipts/bf489be0b160) (`ACCEPTED`, commit `54f25f8`, 7 headline theorems, partial claim [`IIS-C-1778`](https://isitsolved.com/claims/1778))
- **Receipt #1 (8 finite-$`\tau`$ census & witness modules):** [isitsolved.com/lean/receipts/31455fc47d7b](https://isitsolved.com/lean/receipts/31455fc47d7b) (`ACCEPTED`, partial claim [`IIS-C-1773`](https://isitsolved.com/claims/1773))

- [`Research/PvsNP/Tau/TauConjecture.lean`](Research/PvsNP/Tau/TauConjecture.lean) (344 LOC) — Constant-free `SLP`, `ShubSmaleTauConjecture`, degree & multiplication root bounds, computable `zMaxGe_of_evalInt` witness certifier.
- [`Research/PvsNP/Tau/TauWitnesses.lean`](Research/PvsNP/Tau/TauWitnesses.lean) (114 LOC) — Verified witnesses for $`\tau = 6, 10, 11, 13`$ and 2-multiplication bound.
- [`Research/PvsNP/Tau/ModularRootBound.lean`](Research/PvsNP/Tau/ModularRootBound.lean) (338 LOC) — Simple-Root Modular Certificate (`intRootCount_le_of_eval_zmod`) and pronic linear baseline `zMaxGe (3 * k) (2 * k)`.
- [`Research/PvsNP/Tau/TauRecords.lean`](Research/PvsNP/Tau/TauRecords.lean) (97 LOC) — Verified new records for $`\tau = 11, 12, 13, 15`$.
- [`Research/PvsNP/Tau/BoundedMult.lean`](Research/PvsNP/Tau/BoundedMult.lean) (158 LOC) — Exact sharpness for $`m = 0, 1, 2, 3`$.
- [`Research/PvsNP/Tau/FoldingRecords.lean`](Research/PvsNP/Tau/FoldingRecords.lean) (350 LOC) — Zero-multiplication addition chains, exact sharpness for $`m = 4`$ (`16` roots), and records for $`\tau = 16, 17, 18`$.
- [`Research/PvsNP/Tau/Canonical.lean`](Research/PvsNP/Tau/Canonical.lean) (1,844 LOC) — Formal soundness of all canonicalization and dead-gate pruning rules (`exists_canonical`, `deadgate_count_bound`, `unusedWires_last_gate`, `zmax9_le_six_of_checklist`, `zmax10_le_seven_of_checklist`).
- [`Research/PvsNP/Tau/CertSoundness.lean`](Research/PvsNP/Tau/CertSoundness.lean) (983 LOC) — Formal soundness of degree propagation, atomic product-mask union bound, dual-number modular evaluation, Taylor-stripped modular certificate, hash-mismatch inequality, and exact CRT zero certification.
- [`Research/PvsNP/Tau/ChirpZ.lean`](Research/PvsNP/Tau/ChirpZ.lean) (1,624 LOC) — Compositional `CanBuild` SLP framework, fraction-free $`q`$-binomial theorem, Bluestein Chirp-$`z`$ identity, division-free Karatsuba multiplication, `tau_karatsuba_growth`, and `tau_refutes_linear`.
- [`Research/PvsNP/Tau/SubquadraticRefutation.lean`](Research/PvsNP/Tau/SubquadraticRefutation.lean) (2,100 LOC) — Division-free Schönhage–Nussbaumer negacyclic FFT over $`\mathbb{Z}[x]`$, `tau_subquadratic_growth`, `tau_refutes_subquadratic` (all real $`c < 2`$), concrete finite crossover `tau_crossover_1884_2049` (`zMaxGe 1884 2049`), and `tau_exists_roots_gt_gates`.
- [`Research/PvsNP/Tau/PadicBarrier.lean`](Research/PvsNP/Tau/PadicBarrier.lean) (276 LOC) — Explicit length-$`4k`$ SLP family and Hensel preimage tree proving `tau_padic_two_pow` ($`2^k`$ distinct roots in $`\mathbb{Z}_2`$).
- [`Research/PvsNP/Tau/RealLowerBound.lean`](Research/PvsNP/Tau/RealLowerBound.lean) (436 LOC) — 5-gate constant-free family `5C` proving `tau_real_5C` ($`8 \cdot 7^{k-1}`$ real roots) and `tau_real_5C_beats_chebyshev`.
- [`Research/PvsNP/Tau/UniformPadicBarrier.lean`](Research/PvsNP/Tau/UniformPadicBarrier.lean) (1,410 LOC) — Cubic $`\mathbb{Z}_2`$ branching (`tau_padic2_cubic`), Fermat prime rate (`tau_padic_fermat`), and Uniform $`p`$-Adic Barrier $`\lim_{p \to \infty} \alpha_{\mathbb{Q}_p} = 1`$ (`tau_padic_rate_arbitrarily_close_to_one`).
- [`Research/PvsNP/Tau/PureSquaringCollapse.lean`](Research/PvsNP/Tau/PureSquaringCollapse.lean) (572 LOC) — Pure-squaring collapse (`slp_pure_squaring_collapse_deg`), canonical escape (`canonicalPowerCircuit_root_mem_three`), and Rojas counterexamples (`rojas_bug1_counterexample`, `rojas_bug2_counterexample`).
- [`Research/PvsNP/Tau/WronskianPowerElimination.lean`](Research/PvsNP/Tau/WronskianPowerElimination.lean) (660 LOC) — Exact 1-step Wronskian elimination (`real_roots_pow_add_le`, `int_roots_pow_add_le`) and width-1 1-addition-block bound (`one_add_block_preimage_le_six`, `real_roots_comp_le_of_preimage_bound`).
- [`Research/PvsNP/Tau/DiscreteMaximumPrinciple.lean`](Research/PvsNP/Tau/DiscreteMaximumPrinciple.lean) (1,141 LOC) — Global-$`\mathbb{Z}`$ Discrete Maximum Principle (`nonlinearPowerSpine_intRootCount_le`, `oddLinearSpine_intRootCount_le_three`, `equalExpCanonicalPowerCircuit_root_mem_five`).
- [`Research/PvsNP/Tau/GapDominanceBound.lean`](Research/PvsNP/Tau/GapDominanceBound.lean) (2,383 LOC) — Multi-segment Cauchy gap dominance (`slp_multi_segment_gap_dominance`) and unconditional elementary $`o(2^\tau)`$ bound (`slp_intRootCount_o_two_pow`).
- [`Research/PvsNP/Tau/TwoAdicMonicAnnihilators.lean`](Research/PvsNP/Tau/TwoAdicMonicAnnihilators.lean) (1,196 LOC) — Constructive $`U`$-conjugation monic annihilators (`triangular_monic_lift`, `logistic_product_reduction`, `parallel_logistic_monic_ode`, `depth3_universal_monic_ode`, `depth4_F3_order6_annihilator`), Legendre's identity (`legendre_v2Fact`), and $`\mathbb{Q}`$-to-$`\mathbb{Z}_2`$ Bautin lift (`bautin_taylor_domination`, `parallel_logistic_weierstrass_bound`, `depth3_weierstrass_bound`).
- [`Research/PvsNP/Tau/L2ReflectionBound.lean`](Research/PvsNP/Tau/L2ReflectionBound.lean) (881 LOC) — Pure-$`\mathbb{Z}`$ algebraic $`L_2`$-reflection identity (`l2Sq_mul_X_sub_eq_one_sub_mul_X`), root product bound (`prod_natAbs_roots_le_l1Norm`), SLP $`\ell_1`$ bound (`slp_l1Norm_le`), and unconditional $`\tau \cdot z_{\mathbb{Z}}(P) \le 3 \cdot 2^\tau`$ (`slp_intRootCount_l2_reflection`, `slp_intRootCount_l2_reflection_shifted`).
- [`Research/PvsNP/Tau/AddComplexityBound.lean`](Research/PvsNP/Tau/AddComplexityBound.lean) (853 LOC) — Exact additive-complexity bounds (`slp_addSubCount_le_one_roots`, `slp_addSubCount_le_two_roots`: $`A \le 2 \implies z_{\mathbb{Z}}(P) \le 3`$ with arbitrarily many multiplications) and sharp 6-gate $`A = 3`$ 5-root witness (`addThreeFiveWitness_five_roots`).
- [`Research/PvsNP/Tau/TwoAdicBautinExtensions.lean`](Research/PvsNP/Tau/TwoAdicBautinExtensions.lean) (229 LOC) — Rational-slope $`\theta < 1`$ Bautin lift (`bautin_taylor_domination_slope`), Depth-4 $`w_3`$-elimination identity (`depth4_w3_elimination`), and universal order-3 $`D_0 = 1`$ annihilator for $`1 + w_2^D`$ (`depth3_one_add_w2_pow_order3`).
- [`Research/PvsNP/Tau/WellSpacedSLPs.lean`](Research/PvsNP/Tau/WellSpacedSLPs.lean) (1,633 LOC) — Multi-segment root-set cover (`slp_gap_dominance_root_cover`), wire-level inductive bound (`slp_well_spaced_wire_bound`), sharp multiplication-only bound (`slp_well_spaced_mul_bound`: $`3 \cdot 2^{a_0 + m_{\mathrm{mul}}}`$), arbitrary well-spaced $`\{+, -\}`$ bound (`slp_well_spaced_add_only_le_three`: $`\le 3`$), and $`2^{|B| + 1}`$ theorem (`slp_well_spaced_intRootCount_le`).

</details>

<details>
<summary><strong>5. Repository Layout</strong></summary>

- [`paper/tau_l2_reflection_and_well_spaced.pdf`](paper/tau_l2_reflection_and_well_spaced.pdf) & [`paper/tau_l2_reflection_and_well_spaced.tex`](paper/tau_l2_reflection_and_well_spaced.tex) — Paper 5 ([`iis:2612.00791`](https://isitsolved.com/journal/ca0c902898bc)) covering pure-$`\mathbb{Z}`$ $`L_2`$-reflection ($`\tau \cdot z_{\mathbb{Z}}(P) \le 3 \cdot 2^\tau`$), well-spaced $`2^{|B|+1}`$ SLPs, exact $`A \le 2`$ & sharp $`A = 3`$ witness, slope-$`\theta < 1`$ Bautin lift, Depth-4 $`w_3`$-elimination, and global obstruction map.
- [`paper/tau_upper_bounds_and_u_conjugation.pdf`](paper/tau_upper_bounds_and_u_conjugation.pdf) & [`paper/tau_upper_bounds_and_u_conjugation.tex`](paper/tau_upper_bounds_and_u_conjugation.tex) — Paper 4 ([`iis:2612.00783`](https://isitsolved.com/journal/74dcc0d9948c)) covering the elementary $`o(2^\tau)`$ bound, Discrete Maximum Principle, Wronskian elimination, constructive $`U`$-conjugation $`2^m`$ annihilators, and Rojas audit counterexamples.
- [`paper/tau_local_rates_barrier.pdf`](paper/tau_local_rates_barrier.pdf) & [`paper/tau_local_rates_barrier.tex`](paper/tau_local_rates_barrier.tex) — Paper 3 ([`iis:2611.00232`](https://isitsolved.com/journal/50c175fa47e7)) covering local exponential growth rates and the Uniform $`p`$-Adic Barrier.
- [`paper/tau_subquadratic_refutation.pdf`](paper/tau_subquadratic_refutation.pdf) & [`paper/tau_subquadratic_refutation.tex`](paper/tau_subquadratic_refutation.tex) — Paper 2 ([`iis:2611.00175`](https://isitsolved.com/journal/0099c1cf2ff2)) covering the unconditional Lean 4 refutation of every real $`c < 2`$, $`z_{\max}(1884) \ge 2049`$, the real-root DAG upper bound, and the $`2`$-adic barrier.
- [`paper/tau_conjecture_z9.pdf`](paper/tau_conjecture_z9.pdf) & [`paper/tau_conjecture_z9.tex`](paper/tau_conjecture_z9.tex) — Paper 1 ([`iis:2611.00113`](https://isitsolved.com/journal/39b8a928ed68)) covering $`z_{\max}(9) = 6`$, $`z_{\max}(10) = 7`$, records up to $`\tau = 18`$, and Lean 4 proofs.
- [`audit/`](audit/) — Red-team audits (`RED_TEAM_AUDIT.md`, `RED_TEAM_AUDIT_EXACT.md`), bug/overclaim log (`BUGS.md`), Phase 1 audit report (`PHASE1_REPORT.md`), external review bundle (`EXTERNAL_REVIEW_BUNDLE.md`), naive Rust enumerator (`naive_tau/`), `python-flint` root counter (`flint_roots.py`), and mutation suite (`mutation/`).
- [`reproduce/`](reproduce/) — Tiered reproduction script (`reproduce.sh`), expected counters (`EXPECTED_OUTPUTS.md`), and per-item digests (`digests/`).
- [`Research/PvsNP/Tau/`](Research/PvsNP/Tau/) — Lean 4.36.0 + Mathlib v4.36.0 formalization (22 modules, 19,622 LOC, 562 theorems/lemmas, `0 sorry`).
- [`experiments/pvsnp/tau/`](experiments/pvsnp/tau/) — Hardened exact-CRT certifier (`tau_certify_exact.c`, `verify_survivors.py`, `EXACT_PIPELINE.md`, `z10_exact_report.md`) plus original provenance files (`tau_z9_unconditional.c`, `verify_z9_all_Z.py`, `z9_unconditional_report.md`).
- [`OEIS_SUBMISSION.txt`](OEIS_SUBMISSION.txt) — OEIS draft for `1, 2, 3, 3, 4, 5, 5, 6, 6, 7`.
- [`outreach/`](outreach/) — Draft correspondence and social summary (prepared for review).

</details>
