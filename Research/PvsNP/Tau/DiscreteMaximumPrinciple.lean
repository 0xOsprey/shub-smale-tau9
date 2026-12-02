module

public import Research.PvsNP.Tau.TauConjecture

@[expose] public section

namespace Research.PvsNP.Tau

/-!
# Global-ℤ Discrete Maximum Principle & Nonlinear Power-Spine Escape

This module formalizes three unconditional integer-root upper bounds discovered during
the Moonshot A investigation (`z_max(τ) ≤ 2^((1 - ε) τ)`), all completely independent of
arbitrary integer constants `M_1, ..., M_k ∈ ℤ` and arbitrarily large power exponents:

1. **Nonlinear Power-Difference Maximum Principle (`nonlinearPowerSpine_intRootCount_le`):**
   For any depth-`k` (`k ≥ 1`) nonlinearly-coupled power-spine over `ℤ`:
     `y_0 = x`,  `y_r = y_{r-1} ^ (2 ^ A_r) + s_r * y_{j_r} ^ (2 ^ B_r) - M_r`
   with `A_r ≥ 2`, `0 ≤ j_r ≤ r - 1`, `B_r < A_{j_r + 1}`, `|s_r| ≤ 2`, and **completely
   arbitrary** integer constants `M_1, ..., M_k ∈ ℤ`:
   - `intRootCount (S.evalPoly) ≤ 3` if `k = 1`,
   - `intRootCount (S.evalPoly) ≤ 5 * 2 ^ (k - 2)` if `k ≥ 2`.
   This covers all width-2 Hénon maps (`c_r ∈ {-2, -1, 0, 1, 2}`), nonlinearly coupled
   power-maps (`y_r = y_{r-1}^{2^L} ± y_{j_r}^{2^{L-1}} - M_r`), and self-loops (`j_r = r - 1`)
   with zero dependence on `A_r, B_r, M_r`.

2. **Odd-Exponent O(1) Collapse (`oddLinearSpine_intRootCount_le_three`):**
   For any depth-`k` (`k ≥ 1`) odd-exponent linearly-coupled power-spine over `ℤ`:
     `y_0 = x`,  `y_r = y_{r-1} ^ (2 * d_r + 1) - ∑_{j < r - 1} c_{r, j} * y_j - M_r`
   with `d_r ≥ 1`, `∑ |c_{r, j}| ≤ 1` (if `d_r = 1`) or `≤ 2 ^ (2 * d_r - 1) - 2` (if `d_r ≥ 2`),
   and **completely arbitrary** `M_1, ..., M_k ∈ ℤ`:
     `intRootCount (S.evalPoly) ≤ 3` for ALL `k ≥ 1`!

3. **Equal-Exponent Canonical Power-Circuit Escape (`equalExpCanonicalPowerCircuit_root_mem_five`):**
   Generalizing `canonicalPowerCircuit_root_mem_three` to allow equal exponents `B_r ≤ A_r`
   (whenever `v_r` is a strictly earlier wire when `B_r = A_r`), every integer root lies
   in `{-2, -1, 0, 1, 2}` (`≤ 5` roots).
-/

open Polynomial

/-! ## 1. Elementary Integer Power-Difference Lower Bounds -/

/-- Exact factorization `a^(2^(n+1)) - b^(2^(n+1)) = (a^(2^n) - b^(2^n)) * (a^(2^n) + b^(2^n))`. -/
private lemma pow_two_pow_succ_sub (a b : ℤ) (n : ℕ) :
    a ^ (2 ^ (n + 1)) - b ^ (2 ^ (n + 1)) =
      (a ^ (2 ^ n) - b ^ (2 ^ n)) * (a ^ (2 ^ n) + b ^ (2 ^ n)) := by
  have hpow : ∀ x : ℤ, x ^ (2 ^ (n + 1)) = (x ^ (2 ^ n)) ^ 2 := by
    intro x
    rw [pow_succ, pow_mul]
  rw [hpow a, hpow b]
  ring

/-- For `n ≥ 1`, `a ^ (2 ^ n) ≥ 0`. -/
private lemma pow_two_pow_nonneg (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ a ^ (2 ^ n) := by
  have h : a ^ (2 ^ n) = (a ^ (2 ^ (n - 1))) ^ 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, pow_mul]
  rw [h]
  exact sq_nonneg _

/-- For `n ≥ 1`, `(a ^ (2 ^ n) + b ^ (2 ^ n)).natAbs = a.natAbs ^ (2 ^ n) + b.natAbs ^ (2 ^ n)`. -/
private lemma natAbs_pow_two_pow_add (a b : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (a ^ (2 ^ n) + b ^ (2 ^ n)).natAbs = a.natAbs ^ (2 ^ n) + b.natAbs ^ (2 ^ n) := by
  have ha : 0 ≤ a ^ (2 ^ n) := pow_two_pow_nonneg a hn
  have hb : 0 ≤ b ^ (2 ^ n) := pow_two_pow_nonneg b hn
  have hab : (a ^ (2 ^ n) + b ^ (2 ^ n)).natAbs =
      (a ^ (2 ^ n)).natAbs + (b ^ (2 ^ n)).natAbs := by
    omega
  rw [hab, Int.natAbs_pow, Int.natAbs_pow]

/-- For `n ≥ 1` and `2 ≤ max a.natAbs b.natAbs`, `4 ≤ (a ^ (2 ^ n) + b ^ (2 ^ n)).natAbs`. -/
private lemma four_le_natAbs_pow_two_pow_add (a b : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hmax : 2 ≤ max a.natAbs b.natAbs) :
    4 ≤ (a ^ (2 ^ n) + b ^ (2 ^ n)).natAbs := by
  rw [natAbs_pow_two_pow_add a b hn]
  have h2n : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn
    simpa using this
  rcases le_max_iff.mp hmax with ha | hb
  · have h1 : 4 ≤ 2 ^ (2 ^ n) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2n
      simpa using this
    have h2 : 2 ^ (2 ^ n) ≤ a.natAbs ^ (2 ^ n) := Nat.pow_le_pow_left ha _
    omega
  · have h1 : 4 ≤ 2 ^ (2 ^ n) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2n
      simpa using this
    have h2 : 2 ^ (2 ^ n) ≤ b.natAbs ^ (2 ^ n) := Nat.pow_le_pow_left hb _
    omega

/-- Monotonicity of `(a^(2^n) - b^(2^n)).natAbs` for `1 ≤ n ≤ m` when `max |a| |b| ≥ 1`. -/
private lemma natAbs_pow_two_pow_sub_mono (a b : ℤ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hmax : 1 ≤ max a.natAbs b.natAbs) :
    (a ^ (2 ^ n) - b ^ (2 ^ n)).natAbs ≤ (a ^ (2 ^ m) - b ^ (2 ^ m)).natAbs := by
  induction hnm with
  | refl => exact le_rfl
  | @step m' hnm' ih =>
    rw [pow_two_pow_succ_sub, Int.natAbs_mul]
    have hpos : 1 ≤ (a ^ (2 ^ m') + b ^ (2 ^ m')).natAbs := by
      rw [natAbs_pow_two_pow_add a b (le_trans hn hnm')]
      rcases le_max_iff.mp hmax with ha | hb
      · have : 1 ≤ a.natAbs ^ (2 ^ m') := Nat.one_le_pow _ _ ha
        omega
      · have : 1 ≤ b.natAbs ^ (2 ^ m') := Nat.one_le_pow _ _ hb
        omega
    calc (a ^ (2 ^ n) - b ^ (2 ^ n)).natAbs
        ≤ (a ^ (2 ^ m') - b ^ (2 ^ m')).natAbs := ih
      _ = (a ^ (2 ^ m') - b ^ (2 ^ m')).natAbs * 1 := (Nat.mul_one _).symm
      _ ≤ (a ^ (2 ^ m') - b ^ (2 ^ m')).natAbs * (a ^ (2 ^ m') + b ^ (2 ^ m')).natAbs :=
          Nat.mul_le_mul_left _ hpos

/-- Core factor-of-4 stretch lemma: for `1 ≤ B < A` and `2 ≤ max |a| |b|`,
`4 * |a^(2^B) - b^(2^B)| ≤ |a^(2^A) - b^(2^A)|`. -/
private lemma four_mul_pow_two_pow_sub_le (a b : ℤ) {B A : ℕ} (hB : 1 ≤ B) (hBA : B < A)
    (hmax : 2 ≤ max a.natAbs b.natAbs) :
    4 * (a ^ (2 ^ B) - b ^ (2 ^ B)).natAbs ≤ (a ^ (2 ^ A) - b ^ (2 ^ A)).natAbs := by
  have h1 : 4 * (a ^ (2 ^ B) - b ^ (2 ^ B)).natAbs ≤
      (a ^ (2 ^ (B + 1)) - b ^ (2 ^ (B + 1))).natAbs := by
    rw [pow_two_pow_succ_sub, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (four_le_natAbs_pow_two_pow_add a b hB hmax)
  have h2 := natAbs_pow_two_pow_sub_mono a b (by omega : 1 ≤ B + 1) (by omega : B + 1 ≤ A)
    (by omega)
  exact le_trans h1 h2

/-- Core factor-of-4 stretch lemma from `B = 0`: for `2 ≤ A`, `a + b ≠ 0`, and `2 ≤ max |a| |b|`,
`4 * |a - b| ≤ |a^(2^A) - b^(2^A)|`. -/
private lemma four_mul_sub_le_pow_two_pow_sub (a b : ℤ) {A : ℕ} (hA : 2 ≤ A)
    (hsum : a + b ≠ 0) (hmax : 2 ≤ max a.natAbs b.natAbs) :
    4 * (a - b).natAbs ≤ (a ^ (2 ^ A) - b ^ (2 ^ A)).natAbs := by
  have h0 : (a - b).natAbs ≤ (a ^ (2 ^ 1) - b ^ (2 ^ 1)).natAbs := by
    rw [pow_two_pow_succ_sub a b 0, Int.natAbs_mul]
    simp only [pow_zero, pow_one]
    have hpos : 1 ≤ (a + b).natAbs := Int.natAbs_pos.mpr hsum
    calc (a - b).natAbs = (a - b).natAbs * 1 := (Nat.mul_one _).symm
      _ ≤ (a - b).natAbs * (a + b).natAbs := Nat.mul_le_mul_left _ hpos
  have h1 := four_mul_pow_two_pow_sub_le a b (by omega : 1 ≤ 1) (by omega : 1 < A) hmax
  exact le_trans (Nat.mul_le_mul_left 4 h0) h1

/-- Unified stretch lemma for any `0 ≤ B < A` with `2 ≤ A`, `a + b ≠ 0`, `2 ≤ max |a| |b|`. -/
private lemma four_mul_pow_two_pow_sub_le_general (a b : ℤ) {B A : ℕ} (hA : 2 ≤ A) (hBA : B < A)
    (hsum : a + b ≠ 0) (hmax : 2 ≤ max a.natAbs b.natAbs) :
    4 * (a ^ (2 ^ B) - b ^ (2 ^ B)).natAbs ≤ (a ^ (2 ^ A) - b ^ (2 ^ A)).natAbs := by
  cases B with
  | zero =>
    simpa using four_mul_sub_le_pow_two_pow_sub a b hA hsum hmax
  | succ B' =>
    exact four_mul_pow_two_pow_sub_le a b (by omega) hBA hmax

/-! ## 2. Theorem 1: Nonlinear Power-Difference Maximum Principle over `ℤ` -/

/-- A depth-`k` nonlinearly-coupled power-spine over `ℤ`:
`y_0 = x`, `y_{i+1} = y_i ^ (2 ^ A_i) + s_i * y_{j_i} ^ (2 ^ B_i) - M_i`
with `A_i ≥ 2`, `0 ≤ j_i ≤ i`, `B_i < A_{j_i}`, `|s_i| ≤ 2`, and arbitrary `M_i ∈ ℤ`. -/
structure NonlinearPowerSpine (k : ℕ) where
  A : Fin k → ℕ
  hA : ∀ i : Fin k, 2 ≤ A i
  j : (i : Fin k) → Fin (i.val + 1)
  B : Fin k → ℕ
  hB : ∀ i : Fin k, B i < A ⟨(j i).val, by omega⟩
  s : Fin k → ℤ
  hs : ∀ i : Fin k, (s i).natAbs ≤ 2
  M : Fin k → ℤ

/-- Wire polynomial `y_r(X) ∈ ℤ[X]` for `r ≤ k`. -/
noncomputable def NonlinearPowerSpine.evalWirePoly {k : ℕ} (S : NonlinearPowerSpine k) :
    (r : ℕ) → r ≤ k → Polynomial ℤ
  | 0, _ => Polynomial.X
  | r + 1, hr =>
      let prev := S.evalWirePoly r (by omega)
      let idx : Fin k := ⟨r, hr⟩
      let back := S.evalWirePoly (S.j idx).val (by have := (S.j idx).isLt; omega)
      prev ^ (2 ^ S.A idx) + Polynomial.C (S.s idx) * back ^ (2 ^ S.B idx) -
        Polynomial.C (S.M idx)

/-- Output polynomial `y_k(X) ∈ ℤ[X]`. -/
noncomputable def NonlinearPowerSpine.evalPoly {k : ℕ} (S : NonlinearPowerSpine k) :
    Polynomial ℤ :=
  S.evalWirePoly k le_rfl

/-- Wire integer value `y_r(x) ∈ ℤ` for `r ≤ k`. -/
def NonlinearPowerSpine.evalWire {k : ℕ} (S : NonlinearPowerSpine k) (x : ℤ) :
    (r : ℕ) → r ≤ k → ℤ
  | 0, _ => x
  | r + 1, hr =>
      let prev := S.evalWire x r (by omega)
      let idx : Fin k := ⟨r, hr⟩
      let back := S.evalWire x (S.j idx).val (by have := (S.j idx).isLt; omega)
      prev ^ (2 ^ S.A idx) + S.s idx * back ^ (2 ^ S.B idx) - S.M idx

/-- Polynomial evaluation matches integer wire evaluation. -/
lemma NonlinearPowerSpine.eval_evalWirePoly {k : ℕ} (S : NonlinearPowerSpine k) (x : ℤ) :
    ∀ (r : ℕ) (hr : r ≤ k), (S.evalWirePoly r hr).eval x = S.evalWire x r hr
  | 0, _ => by simp [evalWirePoly, evalWire]
  | r + 1, hr => by
      simp only [evalWirePoly, evalWire, eval_sub, eval_add, eval_pow, eval_mul, eval_C]
      rw [S.eval_evalWirePoly x r (by omega),
        S.eval_evalWirePoly x (S.j ⟨r, hr⟩).val (by have := (S.j ⟨r, hr⟩).isLt; omega)]

/-- Every wire `y_r(X)` is monic of strictly positive degree `∏_{t < r} 2 ^ A_t` (for `r ≤ k`),
hence strictly increasing in degree and nonzero. -/
private lemma NonlinearPowerSpine.wire_monic_and_deg {k : ℕ} (S : NonlinearPowerSpine k) :
    ∀ (r : ℕ) (hr : r ≤ k),
      (S.evalWirePoly r hr).Monic ∧
      1 ≤ (S.evalWirePoly r hr).natDegree ∧
      (∀ (m : ℕ) (hm : m < r),
        2 ^ (S.A ⟨m, by omega⟩) * (S.evalWirePoly m (by omega)).natDegree ≤
          (S.evalWirePoly r hr).natDegree)
  | 0, _ => by
      refine ⟨by simp [evalWirePoly, Polynomial.monic_X], by simp [evalWirePoly], fun m hm => by omega⟩
  | r + 1, hr => by
      have ih := S.wire_monic_and_deg r (by omega)
      set idx : Fin k := ⟨r, hr⟩
      set prev := S.evalWirePoly r (by omega)
      set jv := (S.j idx).val
      have hjv_lt : jv < r + 1 := (S.j idx).isLt
      set back := S.evalWirePoly jv (by omega)
      have hprev_monic : prev.Monic := ih.1
      have hprev_deg_pos : 1 ≤ prev.natDegree := ih.2.1
      have hmain_monic : (prev ^ (2 ^ S.A idx)).Monic := hprev_monic.pow _
      have hmain_deg : (prev ^ (2 ^ S.A idx)).natDegree = 2 ^ S.A idx * prev.natDegree := by
        rw [hprev_monic.natDegree_pow]
      -- Show deg(C (s idx) * back ^ (2 ^ B idx) - C (M idx)) < deg(prev ^ (2 ^ A idx))
      have hback_pow_deg : (back ^ (2 ^ S.B idx)).natDegree < (prev ^ (2 ^ S.A idx)).natDegree := by
        have h1 : (back ^ (2 ^ S.B idx)).natDegree ≤ 2 ^ S.B idx * back.natDegree :=
          natDegree_pow_le
        have hB_lt : S.B idx < S.A ⟨jv, by omega⟩ := S.hB idx
        have hpow_lt : 2 ^ S.B idx < 2 ^ S.A ⟨jv, by omega⟩ :=
          Nat.pow_lt_pow_right (by omega : 1 < 2) hB_lt
        have hback_pos : 1 ≤ back.natDegree := (S.wire_monic_and_deg jv (by omega)).2.1
        by_cases hjr : jv = r
        · have hAeq : S.A ⟨jv, by omega⟩ = S.A idx := by congr 1; exact Fin.ext hjr
          have hback_eq : back = prev := by
            simp only [back, prev, hjr]
          rw [hmain_deg]
          have : 2 ^ S.B idx * back.natDegree < 2 ^ S.A idx * prev.natDegree := by
            rw [hback_eq]
            exact Nat.mul_lt_mul_of_pos_right (by simpa [hAeq] using hpow_lt) (by omega)
          exact lt_of_le_of_lt h1 this
        · have hjv_lt_r : jv < r := by omega
          have hstep := ih.2.2 jv hjv_lt_r
          have h2 : 2 ^ S.B idx * back.natDegree < 2 ^ S.A ⟨jv, by omega⟩ * back.natDegree :=
            Nat.mul_lt_mul_of_pos_right hpow_lt (by omega)
          have h3 : prev.natDegree < 2 ^ S.A idx * prev.natDegree := by
            have h4 : 4 ≤ 2 ^ S.A idx := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (S.hA idx)
              simpa using this
            nlinarith
          rw [hmain_deg]
          exact lt_of_le_of_lt h1 (lt_trans h2 (lt_of_le_of_lt hstep h3))
      have hrem_deg :
          (Polynomial.C (S.s idx) * back ^ (2 ^ S.B idx) - Polynomial.C (S.M idx)).natDegree <
            (prev ^ (2 ^ S.A idx)).natDegree := by
        have hterm1 : (Polynomial.C (S.s idx) * back ^ (2 ^ S.B idx)).natDegree ≤
            (back ^ (2 ^ S.B idx)).natDegree := by
          calc (Polynomial.C (S.s idx) * back ^ (2 ^ S.B idx)).natDegree
              ≤ (Polynomial.C (S.s idx)).natDegree + (back ^ (2 ^ S.B idx)).natDegree :=
                natDegree_mul_le
            _ = (back ^ (2 ^ S.B idx)).natDegree := by rw [natDegree_C, zero_add]
        have hmain_pos : 1 ≤ (prev ^ (2 ^ S.A idx)).natDegree := by
          rw [hmain_deg]
          have h4 : 4 ≤ 2 ^ S.A idx := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (S.hA idx)
            simpa using this
          nlinarith
        have hterm2 : (Polynomial.C (S.M idx)).natDegree < (prev ^ (2 ^ S.A idx)).natDegree := by
          rw [natDegree_C]; omega
        exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt hterm1 hback_pow_deg) hterm2)
      have heq : S.evalWirePoly (r + 1) hr =
          prev ^ (2 ^ S.A idx) +
            (Polynomial.C (S.s idx) * back ^ (2 ^ S.B idx) - Polynomial.C (S.M idx)) := by
        simp only [evalWirePoly, prev, back, idx, jv]
        ring
      have hmonic : (S.evalWirePoly (r + 1) hr).Monic := by
        rw [heq]
        exact hmain_monic.add_of_left (Polynomial.degree_lt_degree hrem_deg)
      have hdeg : (S.evalWirePoly (r + 1) hr).natDegree = 2 ^ S.A idx * prev.natDegree := by
        rw [heq, natDegree_add_eq_left_of_natDegree_lt hrem_deg, hmain_deg]
      refine ⟨hmonic, ?_, ?_⟩
      · rw [hdeg]
        have h4 : 4 ≤ 2 ^ S.A idx := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (S.hA idx)
          simpa using this
        nlinarith
      · intro m hm
        rw [hdeg]
        by_cases hmr : m = r
        · subst hmr; exact le_rfl
        · have hm_lt : m < r := by omega
          have hprev_ge := ih.2.2 m hm_lt
          have h4 : 1 ≤ 2 ^ S.A idx := Nat.one_le_pow _ _ (by omega)
          calc 2 ^ S.A ⟨m, by omega⟩ * (S.evalWirePoly m (by omega)).natDegree
              ≤ prev.natDegree := hprev_ge
            _ = 1 * prev.natDegree := (Nat.one_mul _).symm
            _ ≤ 2 ^ S.A idx * prev.natDegree := Nat.mul_le_mul_right _ h4

lemma NonlinearPowerSpine.evalPoly_ne_zero {k : ℕ} (S : NonlinearPowerSpine k) :
    S.evalPoly ≠ 0 :=
  (S.wire_monic_and_deg k le_rfl).1.ne_zero

/-- Truncate a depth-`k` nonlinear power-spine to depth `r` (`1 ≤ r ≤ k`) and shift its final
constant `M_{r-1}` to `M_{r-1} + c`, so that the new output equals `y_r(x) - c`. -/
def NonlinearPowerSpine.truncateShift {k : ℕ} (S : NonlinearPowerSpine k)
    (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ k) (c : ℤ) : NonlinearPowerSpine r where
  A i := S.A ⟨i.val, by omega⟩
  hA i := S.hA ⟨i.val, by omega⟩
  j i := S.j ⟨i.val, by omega⟩
  B i := S.B ⟨i.val, by omega⟩
  hB i := S.hB ⟨i.val, by omega⟩
  s i := S.s ⟨i.val, by omega⟩
  hs i := S.hs ⟨i.val, by omega⟩
  M i := if i.val + 1 = r then S.M ⟨i.val, by omega⟩ + c else S.M ⟨i.val, by omega⟩

private lemma NonlinearPowerSpine.truncateShift_evalWire_lt {k : ℕ} (S : NonlinearPowerSpine k)
    (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) (c x : ℤ) :
    ∀ (m : ℕ) (hm : m < r),
      (S.truncateShift r hr1 hrk c).evalWire x m (by omega) = S.evalWire x m (by omega)
  | 0, _ => by simp [evalWire]
  | m + 1, hm => by
      have hne : ¬ (m + 1 = r) := by omega
      have hj_lt : (S.j ⟨m, by omega⟩).val < m + 1 := (S.j ⟨m, by omega⟩).isLt
      have ih1 := S.truncateShift_evalWire_lt r hr1 hrk c x m (by omega)
      have ih2 := S.truncateShift_evalWire_lt r hr1 hrk c x (S.j ⟨m, by omega⟩).val (by omega)
      set S' := S.truncateShift r hr1 hrk c
      have hM : S'.M ⟨m, by omega⟩ = S.M ⟨m, by omega⟩ := by simp [S', truncateShift, hne]
      have hA : S'.A ⟨m, by omega⟩ = S.A ⟨m, by omega⟩ := rfl
      have hB : S'.B ⟨m, by omega⟩ = S.B ⟨m, by omega⟩ := rfl
      have hs : S'.s ⟨m, by omega⟩ = S.s ⟨m, by omega⟩ := rfl
      have hj : S'.j ⟨m, by omega⟩ = S.j ⟨m, by omega⟩ := rfl
      simp only [evalWire, hM, hA, hB, hs, hj]
      rw [ih1, ih2]

private lemma NonlinearPowerSpine.truncateShift_evalWire_top {k : ℕ} (S : NonlinearPowerSpine k)
    (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) (c x : ℤ) :
    (S.truncateShift r hr1 hrk c).evalWire x r le_rfl = S.evalWire x r hrk - c := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hj_lt : (S.j ⟨r', by omega⟩).val < r' + 1 := (S.j ⟨r', by omega⟩).isLt
  have ih1 := S.truncateShift_evalWire_lt (r' + 1) hr1 hrk c x r' (by omega)
  have ih2 := S.truncateShift_evalWire_lt (r' + 1) hr1 hrk c x (S.j ⟨r', by omega⟩).val (by omega)
  set S' := S.truncateShift (r' + 1) hr1 hrk c
  have hM : S'.M ⟨r', by omega⟩ = S.M ⟨r', by omega⟩ + c := by simp [S', truncateShift]
  have hA : S'.A ⟨r', by omega⟩ = S.A ⟨r', by omega⟩ := rfl
  have hB : S'.B ⟨r', by omega⟩ = S.B ⟨r', by omega⟩ := rfl
  have hs : S'.s ⟨r', by omega⟩ = S.s ⟨r', by omega⟩ := rfl
  have hj : S'.j ⟨r', by omega⟩ = S.j ⟨r', by omega⟩ := rfl
  simp only [evalWire, hM, hA, hB, hs, hj]
  rw [ih1, ih2]
  ring

/-- Core contradiction lemma of the Nonlinear Power-Difference Maximum Principle:
if `x, x₀` are roots of `y_k = 0` with `|x₀| ≥ 2`, `x ≠ x₀`, and `y_r(x) ≠ -y_r(x₀)` for all
`r = 0, ..., k - 1`, then a contradiction arises at the wire `r*` maximizing
`δ_r = |y_r(x)^(2^A_r) - y_r(x₀)^(2^A_r)|`. -/
private lemma nonlinearPowerSpine_no_unpaired_root {k : ℕ} (hk : 1 ≤ k)
    (S : NonlinearPowerSpine k) {x x₀ : ℤ}
    (hx : S.evalWire x k le_rfl = 0) (hx₀ : S.evalWire x₀ k le_rfl = 0)
    (hx₀_big : 2 ≤ x₀.natAbs) (hne : x ≠ x₀)
    (hno_neg : ∀ (r : ℕ) (hr : r < k),
      S.evalWire x r (by omega) + S.evalWire x₀ r (by omega) ≠ 0) :
    False := by
  let a : Fin (k + 1) → ℤ := fun i => S.evalWire x i.val (by omega)
  let b : Fin (k + 1) → ℤ := fun i => S.evalWire x₀ i.val (by omega)
  let δ : Fin k → ℕ := fun i =>
    ((a ⟨i.val, by omega⟩) ^ (2 ^ S.A i) - (b ⟨i.val, by omega⟩) ^ (2 ^ S.A i)).natAbs
  have hnonempty : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨rstar, _, hrstar_max⟩ := Finset.exists_max_image Finset.univ δ hnonempty
  -- δ 0 ≥ 4 because |x₀| ≥ 2, x ≠ x₀, x + x₀ ≠ 0, A 0 ≥ 2
  have hδ0 : 4 ≤ δ ⟨0, hk⟩ := by
    have hsum0 : x + x₀ ≠ 0 := by simpa [NonlinearPowerSpine.evalWire] using hno_neg 0 hk
    have hdiff0 : 1 ≤ (x - x₀).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hmax0 : 2 ≤ max x.natAbs x₀.natAbs := le_trans hx₀_big (le_max_right _ _)
    have hstretch := four_mul_sub_le_pow_two_pow_sub x x₀ (S.hA ⟨0, hk⟩) hsum0 hmax0
    have hδ0_eq : δ ⟨0, hk⟩ = (x ^ (2 ^ S.A ⟨0, hk⟩) - x₀ ^ (2 ^ S.A ⟨0, hk⟩)).natAbs := by
      simp [δ, a, b, NonlinearPowerSpine.evalWire]
    rw [hδ0_eq]
    omega
  have hδ_big : 4 ≤ δ rstar := le_trans hδ0 (hrstar_max ⟨0, hk⟩ (Finset.mem_univ _))
  -- Step r = rstar + 1
  set jv : Fin (rstar.val + 1) := S.j rstar
  set jidx : Fin k := ⟨jv.val, by omega⟩
  have hback_le :
      4 * ((a ⟨jv.val, by omega⟩) ^ (2 ^ S.B rstar) -
        (b ⟨jv.val, by omega⟩) ^ (2 ^ S.B rstar)).natAbs ≤ δ rstar := by
    set aj := a ⟨jv.val, by omega⟩
    set bj := b ⟨jv.val, by omega⟩
    by_cases hsmall : max aj.natAbs bj.natAbs ≤ 1
    · have ha1 : aj.natAbs ≤ 1 := le_trans (le_max_left _ _) hsmall
      have hb1 : bj.natAbs ≤ 1 := le_trans (le_max_right _ _) hsmall
      have hsumj : aj + bj ≠ 0 := hno_neg jv.val (by omega)
      have hdiff_le1 : (aj ^ (2 ^ S.B rstar) - bj ^ (2 ^ S.B rstar)).natAbs ≤ 1 := by
        cases hB0 : S.B rstar with
        | zero =>
          simp only [pow_zero, pow_one]
          omega
        | succ B' =>
          have ha_nn : 0 ≤ aj ^ (2 ^ (B' + 1)) := pow_two_pow_nonneg aj (by omega)
          have hb_nn : 0 ≤ bj ^ (2 ^ (B' + 1)) := pow_two_pow_nonneg bj (by omega)
          have ha_le : (aj ^ (2 ^ (B' + 1))).natAbs ≤ 1 := by
            rw [Int.natAbs_pow]
            exact le_trans (Nat.pow_le_pow_left ha1 _) (by simp)
          have hb_le : (bj ^ (2 ^ (B' + 1))).natAbs ≤ 1 := by
            rw [Int.natAbs_pow]
            exact le_trans (Nat.pow_le_pow_left hb1 _) (by simp)
          omega
      omega
    · have hmaxj : 2 ≤ max aj.natAbs bj.natAbs := by omega
      have hstretch := four_mul_pow_two_pow_sub_le_general aj bj (S.hA jidx) (S.hB rstar)
        (hno_neg jv.val (by omega)) hmaxj
      exact le_trans hstretch (hrstar_max jidx (Finset.mem_univ _))
  -- Difference identity at wire rstar + 1 (constants M cancel!)
  have hdiff_eq :
      a ⟨rstar.val + 1, by omega⟩ - b ⟨rstar.val + 1, by omega⟩ =
        ((a ⟨rstar.val, by omega⟩) ^ (2 ^ S.A rstar) -
          (b ⟨rstar.val, by omega⟩) ^ (2 ^ S.A rstar)) +
        S.s rstar * ((a ⟨jv.val, by omega⟩) ^ (2 ^ S.B rstar) -
          (b ⟨jv.val, by omega⟩) ^ (2 ^ S.B rstar)) := by
    change S.evalWire x (rstar.val + 1) (by omega) -
      S.evalWire x₀ (rstar.val + 1) (by omega) = _
    simp only [NonlinearPowerSpine.evalWire]
    ring
  -- Triangle inequality gives 2 * |a_{rstar+1} - b_{rstar+1}| ≥ δ rstar (hence ≥ 2)
  have hnext_diff :
      δ rstar ≤ 2 * (a ⟨rstar.val + 1, by omega⟩ - b ⟨rstar.val + 1, by omega⟩).natAbs := by
    set U : ℤ := (a ⟨rstar.val, by omega⟩) ^ (2 ^ S.A rstar) -
      (b ⟨rstar.val, by omega⟩) ^ (2 ^ S.A rstar)
    set V : ℤ := (a ⟨jv.val, by omega⟩) ^ (2 ^ S.B rstar) -
      (b ⟨jv.val, by omega⟩) ^ (2 ^ S.B rstar)
    have hU : U.natAbs = δ rstar := rfl
    have hsV : (S.s rstar * V).natAbs ≤ 2 * V.natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (S.hs rstar)
    have htri : U.natAbs ≤ (U + S.s rstar * V).natAbs + (S.s rstar * V).natAbs := by
      have : U = (U + S.s rstar * V) + -(S.s rstar * V) := by ring
      calc U.natAbs = ((U + S.s rstar * V) + -(S.s rstar * V)).natAbs := by rw [← this]
        _ ≤ (U + S.s rstar * V).natAbs + (-(S.s rstar * V)).natAbs := Int.natAbs_add_le _ _
        _ = (U + S.s rstar * V).natAbs + (S.s rstar * V).natAbs := by rw [Int.natAbs_neg]
    rw [← hdiff_eq, hU] at htri
    omega
  -- Case split on whether rstar + 1 = k or rstar + 1 < k
  by_cases htop : rstar.val + 1 = k
  · have ha_top : a ⟨rstar.val + 1, by omega⟩ = 0 := by
      change S.evalWire x (rstar.val + 1) (by omega) = 0
      simpa [htop] using hx
    have hb_top : b ⟨rstar.val + 1, by omega⟩ = 0 := by
      change S.evalWire x₀ (rstar.val + 1) (by omega) = 0
      simpa [htop] using hx₀
    rw [ha_top, hb_top, sub_self, Int.natAbs_zero] at hnext_diff
    omega
  · have hlt : rstar.val + 1 < k := by omega
    set nextIdx : Fin k := ⟨rstar.val + 1, hlt⟩
    set an := a ⟨rstar.val + 1, by omega⟩
    set bn := b ⟨rstar.val + 1, by omega⟩
    have hdiff_ge2 : 2 ≤ (an - bn).natAbs := by omega
    have hsum_n : an + bn ≠ 0 := hno_neg (rstar.val + 1) hlt
    have hmax_n : 2 ≤ max an.natAbs bn.natAbs := by
      by_contra hlt2
      have ha1 : an.natAbs ≤ 1 := by omega
      have hb1 : bn.natAbs ≤ 1 := by omega
      omega
    have hstretch_n := four_mul_sub_le_pow_two_pow_sub an bn (S.hA nextIdx) hsum_n hmax_n
    have hmax_bound : δ nextIdx ≤ δ rstar := hrstar_max nextIdx (Finset.mem_univ _)
    change 4 * (an - bn).natAbs ≤ δ nextIdx at hstretch_n
    omega

/-- Explicit upper bound sequence for `NonlinearPowerSpine k`: `3` for `k = 1`, `5 * 2^(k-2)` for `k ≥ 2`. -/
def spineRootBound (k : ℕ) : ℕ :=
  if k ≤ 1 then 3 else 5 * 2 ^ (k - 2)

private lemma spineRootBound_sum (k : ℕ) (hk : 2 ≤ k) :
    2 + ∑ r ∈ Finset.Ico 1 k, spineRootBound r = spineRootBound k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [spineRootBound]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
    have h1 : 2 + ∑ r ∈ Finset.Ico 1 m, spineRootBound r = spineRootBound m := ih
    have hm1 : ¬ m ≤ 1 := by omega
    have hm2 : ¬ m + 1 ≤ 1 := by omega
    simp only [spineRootBound, hm1, hm2, ↓reduceIte] at h1 ⊢
    have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [hsub, pow_succ]
    omega

/-- **Theorem 1 (Nonlinear Power-Difference Maximum Principle over `ℤ`):**
Every depth-`k` (`k ≥ 1`) nonlinearly-coupled power-spine `S : NonlinearPowerSpine k` with
arbitrary integer constants `M_1, ..., M_k ∈ ℤ` satisfies
`intRootCount S.evalPoly ≤ spineRootBound k` (i.e. `≤ 3` for `k = 1`, `≤ 5 * 2 ^ (k - 2)` for `k ≥ 2`),
completely independent of all exponents `A_i, B_i` and constants `M_i`. -/
theorem nonlinearPowerSpine_intRootCount_le :
    ∀ (k : ℕ) (_hk : 1 ≤ k) (S : NonlinearPowerSpine k),
      intRootCount S.evalPoly ≤ spineRootBound k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk S
    set R := intRootSet S.evalPoly
    have hR_eval : ∀ x ∈ R, S.evalWire x k le_rfl = 0 := by
      intro x hx
      have h1 : S.evalPoly.eval x = 0 :=
        Polynomial.IsRoot.def.mp ((Polynomial.mem_roots S.evalPoly_ne_zero).mp
          (Multiset.mem_toFinset.mp hx))
      simpa [NonlinearPowerSpine.evalPoly, S.eval_evalWirePoly x k le_rfl] using h1
    by_cases hbig : ∃ x₀ ∈ R, 2 ≤ x₀.natAbs
    · obtain ⟨x₀, hx₀R, hx₀_big⟩ := hbig
      have hx₀_zero : S.evalWire x₀ k le_rfl = 0 := hR_eval x₀ hx₀R
      -- Every root x ∈ R lies in {x₀, -x₀} ∪ ⋃_{1 ≤ r < k} intRootSet (S.truncateShift r _ _ (-y_r(x₀)))
      let T : Finset ℤ :=
        ({x₀, -x₀} : Finset ℤ) ∪
          (Finset.Ico 1 k).biUnion (fun r =>
            if hr : 1 ≤ r ∧ r < k then
              intRootSet (S.truncateShift r hr.1 (le_of_lt hr.2) (-S.evalWire x₀ r (le_of_lt hr.2))).evalPoly
            else ∅)
      have hsub : R ⊆ T := by
        intro x hxR
        by_cases hxx₀ : x = x₀ ∨ x = -x₀
        · apply Finset.mem_union_left
          rcases hxx₀ with rfl | rfl <;> simp
        · push Not at hxx₀
          have hneg_exists : ∃ r : ℕ, ∃ hr : r < k,
              S.evalWire x r (by omega) + S.evalWire x₀ r (by omega) = 0 := by
            by_contra hall
            push Not at hall
            exact nonlinearPowerSpine_no_unpaired_root hk S (hR_eval x hxR) hx₀_zero hx₀_big
              hxx₀.1 hall
          obtain ⟨r, hr, hsum⟩ := hneg_exists
          have hr1 : 1 ≤ r := by
            by_contra hr0
            have h0 : r = 0 := by omega
            subst h0
            simp only [NonlinearPowerSpine.evalWire] at hsum
            exact hxx₀.2 (by omega)
          apply Finset.mem_union_right
          apply Finset.mem_biUnion.mpr
          refine ⟨r, Finset.mem_Ico.mpr ⟨hr1, hr⟩, ?_⟩
          have hcond : 1 ≤ r ∧ r < k := ⟨hr1, hr⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          set S' := S.truncateShift r hr1 (le_of_lt hr) (-S.evalWire x₀ r (le_of_lt hr))
          rw [intRootSet, Multiset.mem_toFinset, Polynomial.mem_roots S'.evalPoly_ne_zero,
            Polynomial.IsRoot.def]
          rw [NonlinearPowerSpine.evalPoly, S'.eval_evalWirePoly x r le_rfl]
          rw [S.truncateShift_evalWire_top r hr1 (le_of_lt hr) (-S.evalWire x₀ r (le_of_lt hr)) x]
          omega
      have hcard_le : R.card ≤ T.card := Finset.card_le_card hsub
      have hT_le : T.card ≤ 2 + ∑ r ∈ Finset.Ico 1 k, spineRootBound r := by
        calc T.card
            ≤ ({x₀, -x₀} : Finset ℤ).card +
                ((Finset.Ico 1 k).biUnion (fun r =>
                  if hr : 1 ≤ r ∧ r < k then
                    intRootSet (S.truncateShift r hr.1 (le_of_lt hr.2)
                      (-S.evalWire x₀ r (le_of_lt hr.2))).evalPoly
                  else ∅)).card := Finset.card_union_le _ _
          _ ≤ 2 + ∑ r ∈ Finset.Ico 1 k,
                (if hr : 1 ≤ r ∧ r < k then
                  intRootSet (S.truncateShift r hr.1 (le_of_lt hr.2)
                    (-S.evalWire x₀ r (le_of_lt hr.2))).evalPoly
                else ∅).card := by
              have hpair : ({x₀, -x₀} : Finset ℤ).card ≤ 2 := by
                exact le_trans (Finset.card_insert_le _ _) (by simp)
              exact Nat.add_le_add hpair Finset.card_biUnion_le
          _ ≤ 2 + ∑ r ∈ Finset.Ico 1 k, spineRootBound r := by
              apply Nat.add_le_add_left
              apply Finset.sum_le_sum
              intro r hr
              have hcond : 1 ≤ r ∧ r < k := Finset.mem_Ico.mp hr
              rw [dite_eq_left_of_eq_true (eq_true hcond)]
              exact ih r hcond.2 hcond.1 _
      by_cases hk1 : k = 1
      · subst hk1
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hT_le
        change R.card ≤ spineRootBound 1
        simp only [spineRootBound, le_refl, ↓reduceIte]
        omega
      · have hk2 : 2 ≤ k := by omega
        rw [spineRootBound_sum k hk2] at hT_le
        exact le_trans hcard_le hT_le
    · push Not at hbig
      have hsub : R ⊆ ({-1, 0, 1} : Finset ℤ) := by
        intro x hx
        have hx1 : x.natAbs ≤ 1 := by have := hbig x hx; omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard : R.card ≤ 3 :=
        le_trans (Finset.card_le_card hsub) (by decide)
      have hbound : 3 ≤ spineRootBound k := by
        unfold spineRootBound
        split_ifs with h1
        · exact le_rfl
        · have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
          omega
      exact le_trans hcard hbound

/-! ## 3. Theorem 2: Odd-Exponent O(1) Collapse (`z_ℤ ≤ 3` for ALL `k ≥ 1`) -/

/-- Exact cube-difference lower bound: if `max |a| |b| ≥ 2`, then `3 * |a - b| ≤ |a^3 - b^3|`. -/
private lemma three_mul_sub_le_cube_sub (a b : ℤ) (hmax : 2 ≤ max a.natAbs b.natAbs) :
    3 * (a - b).natAbs ≤ (a ^ 3 - b ^ 3).natAbs := by
  have hfact : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hfact, Int.natAbs_mul, Nat.mul_comm]
  apply Nat.mul_le_mul_left
  have hquad : (3 : ℤ) ≤ a ^ 2 + a * b + b ^ 2 := by
    have h4 : 4 * (a ^ 2 + a * b + b ^ 2) = 3 * a ^ 2 + (a + 2 * b) ^ 2 := by ring
    have h4' : 4 * (a ^ 2 + a * b + b ^ 2) = 3 * b ^ 2 + (b + 2 * a) ^ 2 := by ring
    rcases le_max_iff.mp hmax with ha | hb
    · have ha2 : (4 : ℤ) ≤ a ^ 2 := by
        have : a ≤ -2 ∨ 2 ≤ a := by omega
        rcases this with h | h <;> nlinarith
      have hsq : (0 : ℤ) ≤ (a + 2 * b) ^ 2 := sq_nonneg _
      linarith
    · have hb2 : (4 : ℤ) ≤ b ^ 2 := by
        have : b ≤ -2 ∨ 2 ≤ b := by omega
        rcases this with h | h <;> nlinarith
      have hsq : (0 : ℤ) ≤ (b + 2 * a) ^ 2 := sq_nonneg _
      linarith
  omega

/-- For any odd exponent `D = 2 * d + 1` (`d ≥ 2`) and `max |a| |b| ≥ 2`,
`2 ^ (2 * d - 1) * |a - b| ≤ |a ^ D - b ^ D|`. -/
private lemma odd_pow_sub_ge (a b : ℤ) {d : ℕ} (hd : 2 ≤ d)
    (hmax : 2 ≤ max a.natAbs b.natAbs) :
    2 ^ (2 * d - 1) * (a - b).natAbs ≤ (a ^ (2 * d + 1) - b ^ (2 * d + 1)).natAbs := by
  -- Helper on ℕ: for u ≥ v ≥ 0, u ≥ 2:
  --   same sign:  2^(2d) * (u - v) ≤ u^(2d+1) - v^(2d+1)
  --   opp sign:   2^(2d-1) * (u + v) ≤ u^(2d+1) + v^(2d+1)
  have hnat_same : ∀ u v : ℕ, v ≤ u → 2 ≤ u →
      2 ^ (2 * d - 1) * (u - v) ≤ u ^ (2 * d + 1) - v ^ (2 * d + 1) := by
    intro u v hvu hu
    have h1 : u ^ (2 * d) * (u - v) ≤ u ^ (2 * d + 1) - v ^ (2 * d + 1) := by
      have hv_le : v ^ (2 * d) ≤ u ^ (2 * d) := Nat.pow_le_pow_left hvu _
      have hv_mul : v ^ (2 * d + 1) ≤ u ^ (2 * d) * v := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right v hv_le
      have hu_mul : u ^ (2 * d + 1) = u ^ (2 * d) * u := pow_succ u (2 * d)
      rw [Nat.mul_sub, ← hu_mul]
      exact Nat.sub_le_sub_left hv_mul _
    have h2 : 2 ^ (2 * d - 1) ≤ u ^ (2 * d) := by
      calc 2 ^ (2 * d - 1) ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ u ^ (2 * d) := Nat.pow_le_pow_left hu _
    exact le_trans (Nat.mul_le_mul_right _ h2) h1
  have hnat_opp : ∀ u v : ℕ, v ≤ u → 2 ≤ u →
      2 ^ (2 * d - 1) * (u + v) ≤ u ^ (2 * d + 1) + v ^ (2 * d + 1) := by
    intro u v hvu hu
    have h1 : u ^ (2 * d) * (u + v) ≤ 2 * (u ^ (2 * d + 1) + v ^ (2 * d + 1)) := by
      have hmul : u ^ (2 * d) * v ≤ u ^ (2 * d) * u := Nat.mul_le_mul_left _ hvu
      have hu_mul : u ^ (2 * d + 1) = u ^ (2 * d) * u := pow_succ u (2 * d)
      rw [Nat.mul_add, ← hu_mul]
      omega
    have h2 : 2 * 2 ^ (2 * d - 1) = 2 ^ (2 * d) := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * d), pow_succ, Nat.mul_comm]
    have h3 : 2 * (2 ^ (2 * d - 1) * (u + v)) ≤ 2 * (u ^ (2 * d + 1) + v ^ (2 * d + 1)) := by
      calc 2 * (2 ^ (2 * d - 1) * (u + v))
          = (2 * 2 ^ (2 * d - 1)) * (u + v) := by ring
        _ = 2 ^ (2 * d) * (u + v) := by rw [h2]
        _ ≤ u ^ (2 * d) * (u + v) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)
        _ ≤ 2 * (u ^ (2 * d + 1) + v ^ (2 * d + 1)) := h1
    omega
  -- Reduce to four sign cases for a, b : ℤ
  have hodd_neg : ∀ z : ℤ, (-z) ^ (2 * d + 1) = -(z ^ (2 * d + 1)) := fun z =>
    Odd.neg_pow ⟨d, rfl⟩ z
  have hpow_nonneg : ∀ z : ℤ, 0 ≤ z → 0 ≤ z ^ (2 * d + 1) := fun z hz => pow_nonneg hz _
  have hcase_pos_pos : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → 2 ≤ max x.natAbs y.natAbs →
      2 ^ (2 * d - 1) * (x - y).natAbs ≤ (x ^ (2 * d + 1) - y ^ (2 * d + 1)).natAbs := by
    intro x y hx hy hxy
    by_cases hle : y.natAbs ≤ x.natAbs
    · have hxu : 2 ≤ x.natAbs := by omega
      have hdiff : (x - y).natAbs = x.natAbs - y.natAbs := by omega
      have hpow_le : y ^ (2 * d + 1) ≤ x ^ (2 * d + 1) :=
        pow_le_pow_left₀ hy (by omega) _
      have hpdiff : (x ^ (2 * d + 1) - y ^ (2 * d + 1)).natAbs =
          x.natAbs ^ (2 * d + 1) - y.natAbs ^ (2 * d + 1) := by
        have hx' := hpow_nonneg x hx
        have hy' := hpow_nonneg y hy
        rw [← Int.natAbs_pow x, ← Int.natAbs_pow y]
        omega
      rw [hdiff, hpdiff]
      exact hnat_same x.natAbs y.natAbs hle hxu
    · have hle' : x.natAbs ≤ y.natAbs := by omega
      have hyu : 2 ≤ y.natAbs := by omega
      have hdiff : (x - y).natAbs = y.natAbs - x.natAbs := by omega
      have hpow_le : x ^ (2 * d + 1) ≤ y ^ (2 * d + 1) :=
        pow_le_pow_left₀ hx (by omega) _
      have hpdiff : (x ^ (2 * d + 1) - y ^ (2 * d + 1)).natAbs =
          y.natAbs ^ (2 * d + 1) - x.natAbs ^ (2 * d + 1) := by
        have hx' := hpow_nonneg x hx
        have hy' := hpow_nonneg y hy
        rw [← Int.natAbs_pow x, ← Int.natAbs_pow y]
        omega
      rw [hdiff, hpdiff]
      exact hnat_same y.natAbs x.natAbs hle' hyu
  have hcase_pos_neg : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → 2 ≤ max x.natAbs y.natAbs →
      2 ^ (2 * d - 1) * (x - (-y)).natAbs ≤ (x ^ (2 * d + 1) - (-y) ^ (2 * d + 1)).natAbs := by
    intro x y hx hy hxy
    have hdiff : (x - (-y)).natAbs = x.natAbs + y.natAbs := by omega
    have hpdiff : (x ^ (2 * d + 1) - (-y) ^ (2 * d + 1)).natAbs =
        x.natAbs ^ (2 * d + 1) + y.natAbs ^ (2 * d + 1) := by
      rw [hodd_neg, sub_neg_eq_add]
      have hx' := hpow_nonneg x hx
      have hy' := hpow_nonneg y hy
      rw [← Int.natAbs_pow x, ← Int.natAbs_pow y]
      omega
    rw [hdiff, hpdiff]
    by_cases hle : y.natAbs ≤ x.natAbs
    · exact hnat_opp x.natAbs y.natAbs hle (by omega)
    · rw [Nat.add_comm x.natAbs y.natAbs, Nat.add_comm (x.natAbs ^ _) (y.natAbs ^ _)]
      exact hnat_opp y.natAbs x.natAbs (by omega) (by omega)
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact hcase_pos_pos a b ha hb hmax
    · have hb' : 0 ≤ -b := by omega
      have hmax' : 2 ≤ max a.natAbs (-b).natAbs := by simpa using hmax
      simpa using hcase_pos_neg a (-b) ha hb' hmax'
  · by_cases hb : 0 ≤ b
    · have ha' : 0 ≤ -a := by omega
      have hmax' : 2 ≤ max b.natAbs (-a).natAbs := by
        rw [Int.natAbs_neg, max_comm]; exact hmax
      have h := hcase_pos_neg b (-a) hb ha' hmax'
      have h1 : (b - - -a).natAbs = (a - b).natAbs := by
        rw [neg_neg, ← Int.natAbs_neg (a - b)]; congr 1; ring
      have h2 : (b ^ (2 * d + 1) - (- -a) ^ (2 * d + 1)).natAbs =
          (a ^ (2 * d + 1) - b ^ (2 * d + 1)).natAbs := by
        rw [neg_neg, ← Int.natAbs_neg (a ^ (2 * d + 1) - b ^ (2 * d + 1))]; congr 1; ring
      rwa [h1, h2] at h
    · have ha' : 0 ≤ -a := by omega
      have hb' : 0 ≤ -b := by omega
      have hmax' : 2 ≤ max (-a).natAbs (-b).natAbs := by simpa using hmax
      have h := hcase_pos_pos (-a) (-b) ha' hb' hmax'
      have h1 : (-a - -b).natAbs = (a - b).natAbs := by
        rw [← Int.natAbs_neg (a - b)]; congr 1; ring
      have h2 : ((-a) ^ (2 * d + 1) - (-b) ^ (2 * d + 1)).natAbs =
          (a ^ (2 * d + 1) - b ^ (2 * d + 1)).natAbs := by
        rw [hodd_neg, hodd_neg, ← Int.natAbs_neg (a ^ (2 * d + 1) - b ^ (2 * d + 1))]
        congr 1; ring
      rwa [h1, h2] at h

/-- Threshold factor for odd exponent `2 * d + 1`: `3` for `d = 1`, `2 ^ (2 * d - 1)` for `d ≥ 2`. -/
def oddThreshold (d : ℕ) : ℕ :=
  if d = 1 then 3 else 2 ^ (2 * d - 1)

private lemma odd_pow_sub_ge_threshold (a b : ℤ) {d : ℕ} (hd : 1 ≤ d)
    (hmax : 2 ≤ max a.natAbs b.natAbs) :
    oddThreshold d * (a - b).natAbs ≤ (a ^ (2 * d + 1) - b ^ (2 * d + 1)).natAbs := by
  unfold oddThreshold
  split_ifs with h1
  · subst h1; exact three_mul_sub_le_cube_sub a b hmax
  · exact odd_pow_sub_ge a b (by omega) hmax

/-- A depth-`k` odd-exponent linearly-coupled power-spine over `ℤ`:
`y_0 = x`, `y_{i+1} = y_i ^ (2 * d_i + 1) - ∑_{t < i} c_{i, t} * y_t - M_i`
with `d_i ≥ 1`, sub-threshold coupling `1 + ∑ |c_{i, t}| < oddThreshold d_i`,
and completely arbitrary integer constants `M_i ∈ ℤ`. -/
structure OddLinearSpine (k : ℕ) where
  d : Fin k → ℕ
  hd : ∀ i : Fin k, 1 ≤ d i
  c : (i : Fin k) → Fin i.val → ℤ
  hc : ∀ i : Fin k, 1 + ∑ t : Fin i.val, (c i t).natAbs < oddThreshold (d i)
  M : Fin k → ℤ

/-- Wire polynomial `y_r(X) ∈ ℤ[X]` for `OddLinearSpine`. -/
noncomputable def OddLinearSpine.evalWirePoly {k : ℕ} (S : OddLinearSpine k) :
    (r : ℕ) → r ≤ k → Polynomial ℤ
  | 0, _ => Polynomial.X
  | r + 1, hr =>
      let prev := S.evalWirePoly r (by omega)
      let idx : Fin k := ⟨r, hr⟩
      let linSum := ∑ t : Fin r, Polynomial.C (S.c idx t) * S.evalWirePoly t.val (by omega)
      prev ^ (2 * S.d idx + 1) - linSum - Polynomial.C (S.M idx)

/-- Output polynomial `y_k(X) ∈ ℤ[X]` for `OddLinearSpine`. -/
noncomputable def OddLinearSpine.evalPoly {k : ℕ} (S : OddLinearSpine k) : Polynomial ℤ :=
  S.evalWirePoly k le_rfl

/-- Wire integer value `y_r(x) ∈ ℤ` for `OddLinearSpine`. -/
def OddLinearSpine.evalWire {k : ℕ} (S : OddLinearSpine k) (x : ℤ) :
    (r : ℕ) → r ≤ k → ℤ
  | 0, _ => x
  | r + 1, hr =>
      let prev := S.evalWire x r (by omega)
      let idx : Fin k := ⟨r, hr⟩
      let linSum := ∑ t : Fin r, S.c idx t * S.evalWire x t.val (by omega)
      prev ^ (2 * S.d idx + 1) - linSum - S.M idx

lemma OddLinearSpine.eval_evalWirePoly {k : ℕ} (S : OddLinearSpine k) (x : ℤ) :
    ∀ (r : ℕ) (hr : r ≤ k), (S.evalWirePoly r hr).eval x = S.evalWire x r hr
  | 0, _ => by simp [evalWirePoly, evalWire]
  | r + 1, hr => by
      simp only [evalWirePoly, evalWire, eval_sub, eval_pow, eval_C]
      rw [S.eval_evalWirePoly x r (by omega)]
      congr 2
      rw [← Polynomial.coe_evalRingHom, map_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp [S.eval_evalWirePoly x t.val (by omega)]

private lemma OddLinearSpine.wire_monic_and_deg {k : ℕ} (S : OddLinearSpine k) :
    ∀ (r : ℕ) (hr : r ≤ k),
      (S.evalWirePoly r hr).Monic ∧
      1 ≤ (S.evalWirePoly r hr).natDegree ∧
      (∀ (m : ℕ) (hm : m < r),
        (S.evalWirePoly m (by omega)).natDegree < (S.evalWirePoly r hr).natDegree)
  | 0, _ => ⟨by simp [evalWirePoly, Polynomial.monic_X], by simp [evalWirePoly], fun m hm => by omega⟩
  | r + 1, hr => by
      have ih := S.wire_monic_and_deg r (by omega)
      set idx : Fin k := ⟨r, hr⟩
      set prev := S.evalWirePoly r (by omega)
      have hmain_monic : (prev ^ (2 * S.d idx + 1)).Monic := ih.1.pow _
      have hmain_deg : (prev ^ (2 * S.d idx + 1)).natDegree =
          (2 * S.d idx + 1) * prev.natDegree := ih.1.natDegree_pow _
      have hprev_lt_main : prev.natDegree < (prev ^ (2 * S.d idx + 1)).natDegree := by
        rw [hmain_deg]
        have := S.hd idx
        have := ih.2.1
        nlinarith
      have hsum_deg :
          (∑ t : Fin r, Polynomial.C (S.c idx t) * S.evalWirePoly t.val (by omega)).natDegree <
            (prev ^ (2 * S.d idx + 1)).natDegree := by
        apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
        apply (Finset.fold_max_lt (prev ^ (2 * S.d idx + 1)).natDegree).mpr
        refine ⟨by omega, fun t _ => ?_⟩
        have h1 : (Polynomial.C (S.c idx t) * S.evalWirePoly t.val (by omega)).natDegree ≤
            (S.evalWirePoly t.val (by omega)).natDegree := by
          calc _ ≤ (Polynomial.C (S.c idx t)).natDegree +
                  (S.evalWirePoly t.val (by omega)).natDegree := natDegree_mul_le
            _ = (S.evalWirePoly t.val (by omega)).natDegree := by rw [natDegree_C, zero_add]
        exact lt_of_le_of_lt h1 (lt_trans (ih.2.2 t.val t.isLt) hprev_lt_main)
      have hrem_deg :
          ((∑ t : Fin r, Polynomial.C (S.c idx t) * S.evalWirePoly t.val (by omega)) +
            Polynomial.C (S.M idx)).natDegree < (prev ^ (2 * S.d idx + 1)).natDegree := by
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hsum_deg ?_)
        rw [natDegree_C]; omega
      have heq : S.evalWirePoly (r + 1) hr =
          prev ^ (2 * S.d idx + 1) -
            ((∑ t : Fin r, Polynomial.C (S.c idx t) * S.evalWirePoly t.val (by omega)) +
              Polynomial.C (S.M idx)) := by
        simp only [evalWirePoly, prev, idx]
        ring
      have hmonic : (S.evalWirePoly (r + 1) hr).Monic := by
        rw [heq]
        exact hmain_monic.sub_of_left (Polynomial.degree_lt_degree hrem_deg)
      have hdeg : (S.evalWirePoly (r + 1) hr).natDegree =
          (2 * S.d idx + 1) * prev.natDegree := by
        rw [heq, natDegree_sub_eq_left_of_natDegree_lt hrem_deg, hmain_deg]
      have hprev_lt_next : prev.natDegree < (S.evalWirePoly (r + 1) hr).natDegree := by
        rw [hdeg, ← hmain_deg]; exact hprev_lt_main
      refine ⟨hmonic, by omega, fun m hm => ?_⟩
      by_cases hmr : m = r
      · subst hmr; exact hprev_lt_next
      · exact lt_trans (ih.2.2 m (by omega)) hprev_lt_next

lemma OddLinearSpine.evalPoly_ne_zero {k : ℕ} (S : OddLinearSpine k) : S.evalPoly ≠ 0 :=
  (S.wire_monic_and_deg k le_rfl).1.ne_zero

/-- **Theorem 2 (Odd-Exponent O(1) Collapse over `ℤ`):**
For ANY `k ≥ 1`, ANY odd exponents `2 * d_i + 1 ≥ 3`, ANY sub-threshold linear couplings,
and ANY completely arbitrary integer constants `M_1, ..., M_k ∈ ℤ`,
`intRootCount S.evalPoly ≤ 3`. -/
theorem oddLinearSpine_intRootCount_le_three {k : ℕ} (hk : 1 ≤ k) (S : OddLinearSpine k) :
    intRootCount S.evalPoly ≤ 3 := by
  set R := intRootSet S.evalPoly
  by_cases hemp : R = ∅
  · change R.card ≤ 3; rw [hemp]; simp
  have hne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
  let x₀ : ℤ := R.min' hne
  have hx₀R : x₀ ∈ R := Finset.min'_mem R hne
  have hR_eval : ∀ x ∈ R, S.evalWire x k le_rfl = 0 := by
    intro x hx
    have h1 : S.evalPoly.eval x = 0 :=
      Polynomial.IsRoot.def.mp ((Polynomial.mem_roots S.evalPoly_ne_zero).mp
        (Multiset.mem_toFinset.mp hx))
    simpa [OddLinearSpine.evalPoly, S.eval_evalWirePoly x k le_rfl] using h1
  have hsub : R ⊆ ({x₀, x₀ + 1, x₀ + 2} : Finset ℤ) := by
    intro x hxR
    have hge : x₀ ≤ x := Finset.min'_le R x hxR
    -- Show (x - x₀).natAbs ≤ 2 via the Discrete Maximum Principle
    have hdiff_le2 : (x - x₀).natAbs ≤ 2 := by
      by_cases heq : x = x₀
      · subst heq; simp
      let a : Fin (k + 1) → ℤ := fun i => S.evalWire x i.val (by omega)
      let b : Fin (k + 1) → ℤ := fun i => S.evalWire x₀ i.val (by omega)
      let dist : Fin k → ℕ := fun i => (a ⟨i.val, by omega⟩ - b ⟨i.val, by omega⟩).natAbs
      obtain ⟨rstar, _, hrstar_max⟩ :=
        Finset.exists_max_image Finset.univ dist ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      set m := dist rstar
      have hm_pos : 1 ≤ m := by
        have h0 : 1 ≤ dist ⟨0, hk⟩ := by
          have h0eq : dist ⟨0, hk⟩ = (x - x₀).natAbs := by
            simp [dist, a, b, OddLinearSpine.evalWire]
          rw [h0eq]
          exact Int.natAbs_pos.mpr (sub_ne_zero.mpr heq)
        exact le_trans h0 (hrstar_max ⟨0, hk⟩ (Finset.mem_univ _))
      -- Bound |a_{rstar}^{D} - b_{rstar}^{D}| ≤ (1 + ∑ |c|) * m
      have hpow_le :
          ((a ⟨rstar.val, by omega⟩) ^ (2 * S.d rstar + 1) -
            (b ⟨rstar.val, by omega⟩) ^ (2 * S.d rstar + 1)).natAbs ≤
            (1 + ∑ t : Fin rstar.val, (S.c rstar t).natAbs) * m := by
        have hstep_eq :
            (a ⟨rstar.val, by omega⟩) ^ (2 * S.d rstar + 1) -
              (b ⟨rstar.val, by omega⟩) ^ (2 * S.d rstar + 1) =
              (a ⟨rstar.val + 1, by omega⟩ - b ⟨rstar.val + 1, by omega⟩) +
                ∑ t : Fin rstar.val,
                  S.c rstar t * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩) := by
          have ha_eq : a ⟨rstar.val + 1, by omega⟩ =
              (a ⟨rstar.val, by omega⟩) ^ (2 * S.d rstar + 1) -
                (∑ t : Fin rstar.val, S.c rstar t * a ⟨t.val, by omega⟩) - S.M rstar := by
            simp [a, OddLinearSpine.evalWire]
          have hb_eq : b ⟨rstar.val + 1, by omega⟩ =
              (b ⟨rstar.val, by omega⟩) ^ (2 * S.d rstar + 1) -
                (∑ t : Fin rstar.val, S.c rstar t * b ⟨t.val, by omega⟩) - S.M rstar := by
            simp [b, OddLinearSpine.evalWire]
          rw [ha_eq, hb_eq]
          have hsum_eq : ∑ t : Fin rstar.val,
              S.c rstar t * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩) =
              (∑ t : Fin rstar.val, S.c rstar t * a ⟨t.val, by omega⟩) -
                (∑ t : Fin rstar.val, S.c rstar t * b ⟨t.val, by omega⟩) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro t _; ring
          rw [hsum_eq]; ring
        rw [hstep_eq]
        have hnext_le : (a ⟨rstar.val + 1, by omega⟩ - b ⟨rstar.val + 1, by omega⟩).natAbs ≤ m := by
          by_cases htop : rstar.val + 1 = k
          · have ha_t : a ⟨rstar.val + 1, by omega⟩ = 0 := by
              change S.evalWire x (rstar.val + 1) (by omega) = 0
              simpa [htop] using hR_eval x hxR
            have hb_t : b ⟨rstar.val + 1, by omega⟩ = 0 := by
              change S.evalWire x₀ (rstar.val + 1) (by omega) = 0
              simpa [htop] using hR_eval x₀ hx₀R
            rw [ha_t, hb_t, sub_self, Int.natAbs_zero]
            exact Nat.zero_le _
          · exact hrstar_max ⟨rstar.val + 1, by omega⟩ (Finset.mem_univ _)
        have hsum_le :
            (∑ t : Fin rstar.val,
              S.c rstar t * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩)).natAbs ≤
              (∑ t : Fin rstar.val, (S.c rstar t).natAbs) * m := by
          have htri : ∀ (s : Finset (Fin rstar.val)) (f : Fin rstar.val → ℤ),
              (∑ t ∈ s, f t).natAbs ≤ ∑ t ∈ s, (f t).natAbs := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | @insert u s' hu ihs =>
              rw [Finset.sum_insert hu, Finset.sum_insert hu]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ihs _)
          calc (∑ t : Fin rstar.val,
                  S.c rstar t * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩)).natAbs
              ≤ ∑ t : Fin rstar.val,
                  (S.c rstar t * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩)).natAbs := htri _ _
            _ = ∑ t : Fin rstar.val,
                  (S.c rstar t).natAbs * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩).natAbs := by
                apply Finset.sum_congr rfl; intro t _; exact Int.natAbs_mul _ _
            _ ≤ ∑ t : Fin rstar.val, (S.c rstar t).natAbs * m := by
                apply Finset.sum_le_sum; intro t _
                exact Nat.mul_le_mul_left _ (hrstar_max ⟨t.val, by omega⟩ (Finset.mem_univ _))
            _ = (∑ t : Fin rstar.val, (S.c rstar t).natAbs) * m := (Finset.sum_mul _ _ _).symm
        calc ((a ⟨rstar.val + 1, by omega⟩ - b ⟨rstar.val + 1, by omega⟩) +
                ∑ t : Fin rstar.val,
                  S.c rstar t * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩)).natAbs
            ≤ (a ⟨rstar.val + 1, by omega⟩ - b ⟨rstar.val + 1, by omega⟩).natAbs +
                (∑ t : Fin rstar.val,
                  S.c rstar t * (a ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩)).natAbs :=
              Int.natAbs_add_le _ _
          _ ≤ m + (∑ t : Fin rstar.val, (S.c rstar t).natAbs) * m :=
              Nat.add_le_add hnext_le hsum_le
          _ = (1 + ∑ t : Fin rstar.val, (S.c rstar t).natAbs) * m := by ring
      -- Force max |a_{rstar}| |b_{rstar}| ≤ 1, hence m ≤ 2
      have hmax_le1 : max (a ⟨rstar.val, by omega⟩).natAbs (b ⟨rstar.val, by omega⟩).natAbs ≤ 1 := by
        by_contra hbig
        have hstretch := odd_pow_sub_ge_threshold (a ⟨rstar.val, by omega⟩)
          (b ⟨rstar.val, by omega⟩) (S.hd rstar) (by omega)
        have hlt_coeff := S.hc rstar
        have hlt_mul : (1 + ∑ t : Fin rstar.val, (S.c rstar t).natAbs) * m <
            oddThreshold (S.d rstar) * m :=
          Nat.mul_lt_mul_of_pos_right hlt_coeff (by omega)
        exact absurd (le_trans hstretch hpow_le) (not_le_of_gt hlt_mul)
      have hm_le2 : m ≤ 2 := by
        have ha1 : (a ⟨rstar.val, by omega⟩).natAbs ≤ 1 := le_trans (le_max_left _ _) hmax_le1
        have hb1 : (b ⟨rstar.val, by omega⟩).natAbs ≤ 1 := le_trans (le_max_right _ _) hmax_le1
        change (a ⟨rstar.val, by omega⟩ - b ⟨rstar.val, by omega⟩).natAbs ≤ 2
        omega
      have h0_le : (x - x₀).natAbs ≤ m := by
        have h0eq : dist ⟨0, hk⟩ = (x - x₀).natAbs := by
          simp [dist, a, b, OddLinearSpine.evalWire]
        rw [← h0eq]
        exact hrstar_max ⟨0, hk⟩ (Finset.mem_univ _)
      exact le_trans h0_le hm_le2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have htriple : ({x₀, x₀ + 1, x₀ + 2} : Finset ℤ).card ≤ 3 := by
    calc ({x₀, x₀ + 1, x₀ + 2} : Finset ℤ).card
        ≤ ({x₀ + 1, x₀ + 2} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({x₀ + 2} : Finset ℤ).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  exact le_trans (Finset.card_le_card hsub) htriple

/-! ## 4. Theorem 3: Equal-Exponent Canonical Power-Circuit Escape (`z_ℤ ≤ 5`) -/

/-- A step of an equal-exponent canonical power-circuit `y_{r+1} = y_r^(2^A) + s * v^(2^B)`
allowing `B ≤ A`, requiring `B < A` only when `v` is the current wire `y_r` itself. -/
structure EqualExpPowerStep (r : ℕ) where
  A : ℕ
  hA : 1 ≤ A
  B : ℕ
  hBA : B ≤ A
  v : Fin (r + 2) -- 0 = 1, 1 = x, ..., r+1 = y_r
  hv_self : v.val = r + 1 → B < A
  s : ℤ
  hs : s = 1 ∨ s = -1

inductive EqualExpPowerCircuit : ℕ → Type
  | nil : EqualExpPowerCircuit 0
  | snoc {r : ℕ} (C : EqualExpPowerCircuit r) (st : EqualExpPowerStep r) :
      EqualExpPowerCircuit (r + 1)

def EqualExpPowerCircuit.evalWire {r : ℕ} : EqualExpPowerCircuit r → ℤ → Fin (r + 2) → ℤ
  | .nil, x, i => if i.val = 0 then 1 else x
  | .snoc (r := r') C st, x, i =>
      if h : i.val < r' + 2 then
        C.evalWire x ⟨i.val, h⟩
      else
        (C.evalWire x ⟨r' + 1, by omega⟩) ^ (2 ^ st.A) +
          st.s * (C.evalWire x st.v) ^ (2 ^ st.B)

def EqualExpPowerCircuit.eval {r : ℕ} (C : EqualExpPowerCircuit r) (x : ℤ) : ℤ :=
  C.evalWire x ⟨r + 1, by omega⟩

/-- For any integer `x` with `|x| ≥ 3`, wire magnitudes are strictly increasing:
`1 = |y_{-1}| < 3 ≤ |y_0| < |y_1| < ... < |y_r|`. -/
private lemma equalExpPowerCircuit_strict_escape {r : ℕ} (C : EqualExpPowerCircuit r) {x : ℤ}
    (hx : 3 ≤ x.natAbs) :
    (∀ i : Fin (r + 2), 1 ≤ i.val → 3 ≤ (C.evalWire x i).natAbs) ∧
    (∀ i j : Fin (r + 2), i.val < j.val →
      (C.evalWire x i).natAbs < (C.evalWire x j).natAbs) := by
  induction C with
  | nil =>
    constructor
    · intro i hi
      have hi0 : ¬ i.val = 0 := by omega
      simpa [EqualExpPowerCircuit.evalWire, hi0] using hx
    · intro i j hij
      have hi0 : i.val = 0 := by omega
      have hj0 : ¬ j.val = 0 := by omega
      simp only [EqualExpPowerCircuit.evalWire, hi0, hj0, ↓reduceIte]
      change 1 < x.natAbs
      omega
  | @snoc r' C st ih =>
    set p : ℤ := C.evalWire x ⟨r' + 1, by omega⟩
    set q : ℤ := C.evalWire x st.v
    set next : ℤ := p ^ (2 ^ st.A) + st.s * q ^ (2 ^ st.B)
    have hp3 : 3 ≤ p.natAbs := ih.1 ⟨r' + 1, by omega⟩ (by simp)
    have hA_pow : 2 ≤ 2 ^ st.A := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) st.hA
      simpa using this
    -- Prove p.natAbs < next.natAbs
    have hlt_next : p.natAbs < next.natAbs := by
      have htri : (p ^ (2 ^ st.A)).natAbs ≤ next.natAbs + (q ^ (2 ^ st.B)).natAbs := by
        have hs1 : (st.s * q ^ (2 ^ st.B)).natAbs = (q ^ (2 ^ st.B)).natAbs := by
          rcases st.hs with hs | hs <;> simp [hs]
        have hrew : p ^ (2 ^ st.A) = next + -(st.s * q ^ (2 ^ st.B)) := by
          simp only [next]; ring
        calc (p ^ (2 ^ st.A)).natAbs
            = (next + -(st.s * q ^ (2 ^ st.B))).natAbs := by rw [← hrew]
          _ ≤ next.natAbs + (-(st.s * q ^ (2 ^ st.B))).natAbs := Int.natAbs_add_le _ _
          _ = next.natAbs + (q ^ (2 ^ st.B)).natAbs := by rw [Int.natAbs_neg, hs1]
      rw [Int.natAbs_pow, Int.natAbs_pow] at htri
      by_cases hself : st.v.val = r' + 1
      · have hBA : st.B < st.A := st.hv_self hself
        have hqeq : q.natAbs = p.natAbs := by
          have hv : st.v = ⟨r' + 1, by omega⟩ := Fin.ext hself
          simp [q, p, hv]
        rw [hqeq] at htri
        have hpow_ge : 2 * 2 ^ st.B ≤ 2 ^ st.A := by
          have : 2 ^ (st.B + 1) ≤ 2 ^ st.A := Nat.pow_le_pow_right (by omega) hBA
          rwa [pow_succ, Nat.mul_comm] at this
        have hsq_le : p.natAbs ^ (2 ^ st.B) * p.natAbs ^ (2 ^ st.B) ≤ p.natAbs ^ (2 ^ st.A) := by
          rw [← pow_add, ← two_mul]
          exact Nat.pow_le_pow_right (by omega) hpow_ge
        have hpb_ge_p : p.natAbs ≤ p.natAbs ^ (2 ^ st.B) :=
          Nat.le_self_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ (by omega))) _
        have hpb_ge3 : 3 ≤ p.natAbs ^ (2 ^ st.B) := le_trans hp3 hpb_ge_p
        nlinarith
      · have hv_lt : st.v.val < r' + 1 := by omega
        have hq_lt_p : q.natAbs < p.natAbs := ih.2 st.v ⟨r' + 1, by omega⟩ hv_lt
        have hq_le : q.natAbs ≤ p.natAbs - 1 := by omega
        -- Show p^(2^A) ≥ (p - 1)^(2^A) + 2*p - 1 > (p - 1)^(2^B) + p
        have hpow_mono : q.natAbs ^ (2 ^ st.B) ≤ (p.natAbs - 1) ^ (2 ^ st.A) := by
          calc q.natAbs ^ (2 ^ st.B)
              ≤ (p.natAbs - 1) ^ (2 ^ st.B) := Nat.pow_le_pow_left hq_le _
            _ ≤ (p.natAbs - 1) ^ (2 ^ st.A) :=
                Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) st.hBA)
        have hgap : (p.natAbs - 1) ^ (2 ^ st.A) + p.natAbs < p.natAbs ^ (2 ^ st.A) := by
          -- Induction on exponent E ≥ 2: (n - 1)^E + n < n^E for n ≥ 3
          have hgen : ∀ E : ℕ, 2 ≤ E → ∀ n : ℕ, 3 ≤ n → (n - 1) ^ E + n < n ^ E := by
            intro E hE
            induction E, hE using Nat.le_induction with
            | base =>
              intro n hn
              have h1 : (n - 1) ^ 2 + (2 * n - 1) = n ^ 2 := by
                have : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
                conv_rhs => rw [this]
                ring_nf; omega
              omega
            | succ E' hE' ihE =>
              intro n hn
              have hprev := ihE n hn
              rw [pow_succ, pow_succ]
              have hle_step : (n - 1) ^ E' * (n - 1) ≤ (n - 1) ^ E' * n :=
                Nat.mul_le_mul_left _ (by omega)
              have hn2 : n < n * n := by nlinarith
              nlinarith
          exact hgen (2 ^ st.A) hA_pow p.natAbs hp3
        omega
    constructor
    · intro i hi
      by_cases hlt : i.val < r' + 2
      · simpa [EqualExpPowerCircuit.evalWire, hlt] using ih.1 ⟨i.val, hlt⟩ hi
      · simp only [EqualExpPowerCircuit.evalWire, hlt, ↓reduceDIte]
        change 3 ≤ next.natAbs
        omega
    · intro i j hij
      by_cases hj : j.val < r' + 2
      · have hi : i.val < r' + 2 := by omega
        simpa [EqualExpPowerCircuit.evalWire, hi, hj] using ih.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · have hi : i.val < r' + 2 := by omega
        simp only [EqualExpPowerCircuit.evalWire, hi, hj, ↓reduceDIte]
        change (C.evalWire x ⟨i.val, hi⟩).natAbs < next.natAbs
        by_cases hir : i.val = r' + 1
        · have heq : (⟨i.val, hi⟩ : Fin (r' + 2)) = ⟨r' + 1, by omega⟩ := Fin.ext hir
          rw [heq]; exact hlt_next
        · exact lt_trans (ih.2 ⟨i.val, hi⟩ ⟨r' + 1, by omega⟩ (by simp; omega)) hlt_next

/-- **Theorem 3 (Equal-Exponent Canonical Power-Circuit Escape):**
Every integer root of an equal-exponent canonical power-circuit lies in `{-2, -1, 0, 1, 2}`
(at most `5` integer roots, completely independent of circuit depth `r` and exponents `A_i, B_i`). -/
theorem equalExpCanonicalPowerCircuit_root_mem_five {r : ℕ} (C : EqualExpPowerCircuit r)
    (x : ℤ) (hroot : C.eval x = 0) :
    x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by
  by_contra h
  have hx3 : 3 ≤ x.natAbs := by omega
  have hge3 := (equalExpPowerCircuit_strict_escape C hx3).1 ⟨r + 1, by omega⟩ (by simp)
  change 3 ≤ (C.eval x).natAbs at hge3
  rw [hroot] at hge3
  simp at hge3

end Research.PvsNP.Tau
