module

public import Research.PvsNP.Tau.TauConjecture

@[expose] public section

namespace Research.PvsNP.Tau

/-!
# Exact Additive-Complexity Root Bound Over `ℤ`: `A ≤ 2 ⇒ z_ℤ(P) ≤ 3`

This module proves unconditionally that **every** constant-free, division-free straight-line
program `P : SLP τ` over `ℤ[X]` using at most `2` addition/subtraction gates (and **arbitrarily
many** multiplication gates, with zero exponent or spacing restrictions) satisfies:

  `P.addSubCount ≤ 2 → P.evalPoly ≠ 0 → intRootCount P.evalPoly ≤ 3`.

This establishes a strict arithmetic separation between `ℤ` and `ℝ`: over `ℝ`, constant-free
SLPs with `A = 2` additions already achieve `5` distinct real roots (`x((x^2 - 1)^2 - x^2)`),
whereas over `ℤ` coprimality (`gcd(x, x^k ± 1) = 1`) and 2-adic/parity constraints cap
`z_ℤ(P)` at `3` (sharp: `x(x^2 - 1)` has `3` roots at `A = 1`, and at `A = 3` we exhibit an
explicit constant-free witness `x((x^2 - 2)^2 - x^2)` with `5` distinct integer roots).
-/

open Polynomial

/-! ## 1. Additive Complexity (`addSubCount`) of an `SLP` -/

/-- Number of addition and subtraction gates (`.add` or `.sub`) in `P : SLP τ`. -/
def SLP.addSubCount : {τ : ℕ} → SLP τ → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc P op _ _ => P.addSubCount + if op = .mul then 0 else 1

/-! ## 2. Exact Monomial / Reduced-Binomial Representations for `A = 0, 1, 2` -/

/-- For `A = 0` (`addSubCount = 0`), every wire of `P : SLP τ` is a pure power `X ^ e`. -/
lemma slp_addSubCount_zero_wire :
    ∀ {τ : ℕ} (P : SLP τ), P.addSubCount = 0 →
      ∀ k : Fin (τ + 2), ∃ e : ℕ, P.evalWire k = Polynomial.X ^ e
  | 0, .nil, _, k => by
      simp only [SLP.evalWire]
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  | τ + 1, .snoc P op i j, h0, k => by
      cases op with
      | add => simp [SLP.addSubCount] at h0
      | sub => simp [SLP.addSubCount] at h0
      | mul =>
          have hP0 : P.addSubCount = 0 := by simpa [SLP.addSubCount] using h0
          simp only [SLP.evalWire]
          split_ifs with hk
          · exact slp_addSubCount_zero_wire P hP0 ⟨k.val, hk⟩
          · rcases slp_addSubCount_zero_wire P hP0 i with ⟨ei, hei⟩
            rcases slp_addSubCount_zero_wire P hP0 j with ⟨ej, hej⟩
            exact ⟨ei + ej, by simp [SLPOp.applyPoly, hei, hej, pow_add]⟩

/-- For `A = 1` (`addSubCount = 1`), there exist `w₁ : Polynomial ℤ` of the form `X^d + C σ`
(`σ ∈ {-1, 1}`, `d : ℕ`) such that every wire of `P` is either `0` or `C s * X^a * w₁^b`
with `s ∈ {-1, 1}`. -/
lemma slp_addSubCount_one_wire :
    ∀ {τ : ℕ} (P : SLP τ), P.addSubCount = 1 →
      ∃ (d : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin (τ + 2),
          P.evalWire k = 0 ∨
          ∃ (s : ℤ) (a b : ℕ), (s = 1 ∨ s = -1) ∧
            P.evalWire k = Polynomial.C s * Polynomial.X ^ a * (Polynomial.X ^ d + Polynomial.C σ) ^ b
  | 0, .nil, h1 => by simp [SLP.addSubCount] at h1
  | τ + 1, .snoc P op i j, h1 => by
      cases op with
      | mul =>
          have hP1 : P.addSubCount = 1 := by simpa [SLP.addSubCount] using h1
          rcases slp_addSubCount_one_wire P hP1 with ⟨d, σ, hσ, hwire⟩
          refine ⟨d, σ, hσ, fun k => ?_⟩
          simp only [SLP.evalWire]
          split_ifs with hk
          · exact hwire ⟨k.val, hk⟩
          · simp only [SLPOp.applyPoly]
            rcases hwire i with hi0 | ⟨si, ai, bi, hsi, hi⟩
            · left; rw [hi0, zero_mul]
            · rcases hwire j with hj0 | ⟨sj, aj, bj, hsj, hj⟩
              · left; rw [hj0, mul_zero]
              · right
                refine ⟨si * sj, ai + aj, bi + bj, ?_, ?_⟩
                · rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> decide
                · rw [hi, hj, map_mul, pow_add, pow_add]; ring
      | add =>
          have hP0 : P.addSubCount = 0 := by simpa [SLP.addSubCount] using h1
          rcases slp_addSubCount_zero_wire P hP0 i with ⟨ei, hei⟩
          rcases slp_addSubCount_zero_wire P hP0 j with ⟨ej, hej⟩
          by_cases hle : ej ≤ ei
          · refine ⟨ei - ej, 1, Or.inl rfl, fun k => ?_⟩
            simp only [SLP.evalWire]
            split_ifs with hk
            · rcases slp_addSubCount_zero_wire P hP0 ⟨k.val, hk⟩ with ⟨ek, hek⟩
              right; exact ⟨1, ek, 0, Or.inl rfl, by simp [hek]⟩
            · right
              refine ⟨1, ej, 1, Or.inl rfl, ?_⟩
              simp only [SLPOp.applyPoly, hei, hej, map_one, one_mul, pow_one]
              rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hle]
          · refine ⟨ej - ei, 1, Or.inl rfl, fun k => ?_⟩
            simp only [SLP.evalWire]
            split_ifs with hk
            · rcases slp_addSubCount_zero_wire P hP0 ⟨k.val, hk⟩ with ⟨ek, hek⟩
              right; exact ⟨1, ek, 0, Or.inl rfl, by simp [hek]⟩
            · right
              refine ⟨1, ei, 1, Or.inl rfl, ?_⟩
              simp only [SLPOp.applyPoly, hei, hej, map_one, one_mul, pow_one]
              rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (by omega), add_comm]
      | sub =>
          have hP0 : P.addSubCount = 0 := by simpa [SLP.addSubCount] using h1
          rcases slp_addSubCount_zero_wire P hP0 i with ⟨ei, hei⟩
          rcases slp_addSubCount_zero_wire P hP0 j with ⟨ej, hej⟩
          by_cases hle : ej ≤ ei
          · refine ⟨ei - ej, -1, Or.inr rfl, fun k => ?_⟩
            simp only [SLP.evalWire]
            split_ifs with hk
            · rcases slp_addSubCount_zero_wire P hP0 ⟨k.val, hk⟩ with ⟨ek, hek⟩
              right; exact ⟨1, ek, 0, Or.inl rfl, by simp [hek]⟩
            · right
              refine ⟨1, ej, 1, Or.inl rfl, ?_⟩
              simp only [SLPOp.applyPoly, hei, hej, map_one, one_mul, pow_one, map_neg]
              rw [mul_add, mul_neg, mul_one, ← pow_add, Nat.add_sub_of_le hle, sub_eq_add_neg]
          · refine ⟨ej - ei, -1, Or.inr rfl, fun k => ?_⟩
            simp only [SLP.evalWire]
            split_ifs with hk
            · rcases slp_addSubCount_zero_wire P hP0 ⟨k.val, hk⟩ with ⟨ek, hek⟩
              right; exact ⟨1, ek, 0, Or.inl rfl, by simp [hek]⟩
            · right
              refine ⟨-1, ei, 1, Or.inr rfl, ?_⟩
              simp only [SLPOp.applyPoly, hei, hej, map_neg, map_one, pow_one]
              have hpow : (Polynomial.X : Polynomial ℤ) ^ ej = Polynomial.X ^ ei * Polynomial.X ^ (ej - ei) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega)]
              rw [hpow]; ring

/-- For `A = 2` (`addSubCount = 2`), every wire of `P` is either `0` or a signed product
of powers of `X`, `w₁ = X^d + C σ`, and a single second-add polynomial `y₂` of the form
`C s₁ * X^a₁ * w₁^b₁ + C s₂ * X^a₂ * w₁^b₂` (or a single monomial `C s₁ * X^a₁ * w₁^b₁`). -/
lemma slp_addSubCount_two_wire :
    ∀ {τ : ℕ} (P : SLP τ), P.addSubCount = 2 →
      ∃ (d : ℕ) (σ : ℤ) (y₂ : Polynomial ℤ),
        (σ = 1 ∨ σ = -1) ∧
        (y₂ = 0 ∨
          (∃ (s₁ : ℤ) (a₁ b₁ : ℕ), (s₁ = 1 ∨ s₁ = -1) ∧
            y₂ = Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁) ∨
          (∃ (s₁ s₂ : ℤ) (a₁ b₁ a₂ b₂ : ℕ), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
            y₂ = Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁ +
                 Polynomial.C s₂ * Polynomial.X ^ a₂ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₂)) ∧
        ∀ k : Fin (τ + 2),
          P.evalWire k = 0 ∨
          ∃ (s : ℤ) (a b c : ℕ), (s = 1 ∨ s = -1) ∧
            P.evalWire k = Polynomial.C s * Polynomial.X ^ a *
              (Polynomial.X ^ d + Polynomial.C σ) ^ b * y₂ ^ c
  | 0, .nil, h2 => by simp [SLP.addSubCount] at h2
  | τ + 1, .snoc P op i j, h2 => by
      cases op with
      | mul =>
          have hP2 : P.addSubCount = 2 := by simpa [SLP.addSubCount] using h2
          rcases slp_addSubCount_two_wire P hP2 with ⟨d, σ, y₂, hσ, hy₂, hwire⟩
          refine ⟨d, σ, y₂, hσ, hy₂, fun k => ?_⟩
          simp only [SLP.evalWire]
          split_ifs with hk
          · exact hwire ⟨k.val, hk⟩
          · simp only [SLPOp.applyPoly]
            rcases hwire i with hi0 | ⟨si, ai, bi, ci, hsi, hi⟩
            · left; rw [hi0, zero_mul]
            · rcases hwire j with hj0 | ⟨sj, aj, bj, cj, hsj, hj⟩
              · left; rw [hj0, mul_zero]
              · right
                refine ⟨si * sj, ai + aj, bi + bj, ci + cj, ?_, ?_⟩
                · rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> decide
                · rw [hi, hj, map_mul, pow_add, pow_add, pow_add]; ring
      | add =>
          have hP1 : P.addSubCount = 1 := by simpa [SLP.addSubCount] using h2
          rcases slp_addSubCount_one_wire P hP1 with ⟨d, σ, hσ, hwire⟩
          let y₂ := P.evalWire i + P.evalWire j
          have hy₂ : y₂ = 0 ∨
              (∃ (s₁ : ℤ) (a₁ b₁ : ℕ), (s₁ = 1 ∨ s₁ = -1) ∧
                y₂ = Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁) ∨
              (∃ (s₁ s₂ : ℤ) (a₁ b₁ a₂ b₂ : ℕ), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
                y₂ = Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁ +
                     Polynomial.C s₂ * Polynomial.X ^ a₂ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₂) := by
            dsimp only [y₂]
            rcases hwire i with hi0 | ⟨si, ai, bi, hsi, hi⟩
            · rcases hwire j with hj0 | ⟨sj, aj, bj, hsj, hj⟩
              · left; rw [hi0, hj0, add_zero]
              · right; left; exact ⟨sj, aj, bj, hsj, by rw [hi0, zero_add, hj]⟩
            · rcases hwire j with hj0 | ⟨sj, aj, bj, hsj, hj⟩
              · right; left; exact ⟨si, ai, bi, hsi, by rw [hj0, add_zero, hi]⟩
              · right; right; exact ⟨si, sj, ai, bi, aj, bj, hsi, hsj, by rw [hi, hj]⟩
          refine ⟨d, σ, y₂, hσ, hy₂, fun k => ?_⟩
          simp only [SLP.evalWire]
          split_ifs with hk
          · rcases hwire ⟨k.val, hk⟩ with h0 | ⟨s, a, b, hs, heq⟩
            · left; exact h0
            · right; exact ⟨s, a, b, 0, hs, by simp [heq]⟩
          · right; exact ⟨1, 0, 0, 1, Or.inl rfl, by simp [SLPOp.applyPoly, y₂]⟩
      | sub =>
          have hP1 : P.addSubCount = 1 := by simpa [SLP.addSubCount] using h2
          rcases slp_addSubCount_one_wire P hP1 with ⟨d, σ, hσ, hwire⟩
          let y₂ := P.evalWire i - P.evalWire j
          have hy₂ : y₂ = 0 ∨
              (∃ (s₁ : ℤ) (a₁ b₁ : ℕ), (s₁ = 1 ∨ s₁ = -1) ∧
                y₂ = Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁) ∨
              (∃ (s₁ s₂ : ℤ) (a₁ b₁ a₂ b₂ : ℕ), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
                y₂ = Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁ +
                     Polynomial.C s₂ * Polynomial.X ^ a₂ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₂) := by
            dsimp only [y₂]
            rcases hwire i with hi0 | ⟨si, ai, bi, hsi, hi⟩
            · rcases hwire j with hj0 | ⟨sj, aj, bj, hsj, hj⟩
              · left; rw [hi0, hj0, sub_zero]
              · right; left
                refine ⟨-sj, aj, bj, ?_, ?_⟩
                · rcases hsj with rfl | rfl <;> decide
                · rw [hi0, zero_sub, hj, map_neg]; ring
            · rcases hwire j with hj0 | ⟨sj, aj, bj, hsj, hj⟩
              · right; left; exact ⟨si, ai, bi, hsi, by rw [hj0, sub_zero, hi]⟩
              · right; right
                refine ⟨si, -sj, ai, bi, aj, bj, hsi, ?_, ?_⟩
                · rcases hsj with rfl | rfl <;> decide
                · rw [hi, hj, map_neg]; ring
          refine ⟨d, σ, y₂, hσ, hy₂, fun k => ?_⟩
          simp only [SLP.evalWire]
          split_ifs with hk
          · rcases hwire ⟨k.val, hk⟩ with h0 | ⟨s, a, b, hs, heq⟩
            · left; exact h0
            · right; exact ⟨s, a, b, 0, hs, by simp [heq]⟩
          · right; exact ⟨1, 0, 0, 1, Or.inl rfl, by simp [SLPOp.applyPoly, y₂]⟩

/-! ## 3. Elementary Diophantine Lemmas over `ℤ` -/

lemma natAbs_eq_one_of_pow_eq_one {x : ℤ} {n : ℕ} (hn : 1 ≤ n) (h : x.natAbs ^ n = 1) :
    x.natAbs = 1 := by
  by_contra hne
  by_cases h0 : x.natAbs = 0
  · rw [h0, zero_pow (by omega)] at h; omega
  · have h2 : 2 ≤ x.natAbs := by omega
    have : 2 ≤ x.natAbs ^ n := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      _ ≤ x.natAbs ^ n := Nat.pow_le_pow_left h2 n
    omega

lemma coprime_x_pow_add_sign (x : ℤ) (d : ℕ) (hd : 1 ≤ d) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    Nat.Coprime x.natAbs (x ^ d + σ).natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd x.natAbs (x ^ d + σ).natAbs
  have hg1 : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg2 : (g : ℤ) ∣ x ^ d + σ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hgxd : (g : ℤ) ∣ x ^ d := dvd_pow hg1 (by omega)
  have hgσ : (g : ℤ) ∣ σ := by
    have : σ = (x ^ d + σ) - x ^ d := by ring
    rw [this]; exact dvd_sub hg2 hgxd
  have hg_dvd_one : g ∣ 1 := by
    rcases hσ with rfl | rfl
    · exact Int.natCast_dvd_natCast.mp hgσ
    · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hgσ)
  exact Nat.eq_one_of_dvd_one hg_dvd_one

lemma natAbs_eq_one_of_coprime_pow_eq {a b p q : ℕ} (hcop : Nat.Coprime a b)
    (hp : 1 ≤ p) (heq : a ^ p = b ^ q) : a = 1 := by
  have h1 : Nat.Coprime (a ^ p) (b ^ q) := (hcop.pow_left p).pow_right q
  rw [heq] at h1
  have hb : b ^ q = 1 := by
    simpa [Nat.coprime_self] using h1
  rw [hb] at heq
  by_contra hne
  by_cases ha0 : a = 0
  · rw [ha0, zero_pow (by omega)] at heq; omega
  · have h2 : 2 ≤ a := by omega
    have : 2 ≤ a ^ p := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
      _ ≤ a ^ p := Nat.pow_le_pow_left h2 p
    omega

lemma card_le_three_of_subset_triple {S : Finset ℤ} {a b c : ℤ}
    (h : ∀ x ∈ S, x = a ∨ x = b ∨ x = c) : S.card ≤ 3 := by
  have hsub : S ⊆ ({a, b, c} : Finset ℤ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h x hx
  calc S.card ≤ ({a, b, c} : Finset ℤ).card := Finset.card_le_card hsub
    _ ≤ 3 := by
        have h1 := Finset.card_insert_le a ({b, c} : Finset ℤ)
        have h2 := Finset.card_insert_le b ({c} : Finset ℤ)
        simp at h1 h2; omega

/-! ## 4. Main Theorems: `A ≤ 1` and Exact `A ≤ 2 ⇒ z_ℤ(P) ≤ 3` -/

/-- **Additive Complexity `A ≤ 1` Bound:**
Every nonzero constant-free `P : SLP τ` with `P.addSubCount ≤ 1` has all integer roots
in `{-1, 0, 1}`, hence `intRootCount P.evalPoly ≤ 3`. -/
theorem slp_addSubCount_le_one_roots {τ : ℕ} (P : SLP τ) (hA : P.addSubCount ≤ 1)
    (hP : P.evalPoly ≠ 0) :
    intRootCount P.evalPoly ≤ 3 := by
  refine card_le_three_of_subset_triple (a := -1) (b := 0) (c := 1) fun x hx => ?_
  have hroot : P.evalPoly.eval x = 0 := (mem_intRootSet_iff.mp hx).2
  by_cases h0 : P.addSubCount = 0
  · rcases slp_addSubCount_zero_wire P h0 ⟨τ + 1, Nat.lt_succ_self _⟩ with ⟨e, he⟩
    change (P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩).eval x = 0 at hroot
    rw [he, Polynomial.eval_pow, Polynomial.eval_X] at hroot
    exact Or.inr (Or.inl (eq_zero_of_pow_eq_zero hroot))
  · have h1 : P.addSubCount = 1 := by omega
    rcases slp_addSubCount_one_wire P h1 with ⟨d, σ, hσ, hwire⟩
    rcases hwire ⟨τ + 1, Nat.lt_succ_self _⟩ with hzero | ⟨s, a, b, hs, heq⟩
    · exact False.elim (hP hzero)
    · change (P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩).eval x = 0 at hroot
      rw [heq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hroot
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
      rcases mul_eq_zero.mp hroot with h1' | h2'
      · rcases mul_eq_zero.mp h1' with hs0 | hxa
        · exact False.elim (hs_ne hs0)
        · exact Or.inr (Or.inl (eq_zero_of_pow_eq_zero hxa))
      · have hw0 : x ^ d + σ = 0 := eq_zero_of_pow_eq_zero h2'
        by_cases hd0 : d = 0
        · subst hd0
          rcases hσ with rfl | rfl
          · simp at hw0
          · -- w1 = 0, so if b ≥ 1 then P.evalPoly = 0!
            cases b with
            | zero => simp at h2'
            | succ b' =>
                exfalso; apply hP
                change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
                rw [heq]; simp
        · have hxd : x ^ d = -σ := by omega
          have habs : x.natAbs ^ d = 1 := by
            rw [← Int.natAbs_pow, hxd]
            rcases hσ with rfl | rfl <;> rfl
          have hx1 := natAbs_eq_one_of_pow_eq_one (by omega) habs
          omega

/-- **Exact Additive Complexity `A ≤ 2` Bound Over `ℤ` (`z_ℤ(P) ≤ 3`):**
Every nonzero constant-free `P : SLP τ` with `P.addSubCount ≤ 2` (and **arbitrarily many**
multiplication gates, with zero exponent or spacing restrictions) satisfies
  `intRootCount P.evalPoly ≤ 3`. -/
theorem slp_addSubCount_le_two_roots {τ : ℕ} (P : SLP τ) (hA : P.addSubCount ≤ 2)
    (hP : P.evalPoly ≠ 0) :
    intRootCount P.evalPoly ≤ 3 := by
  by_cases h1 : P.addSubCount ≤ 1
  · exact slp_addSubCount_le_one_roots P h1 hP
  · have h2 : P.addSubCount = 2 := by omega
    rcases slp_addSubCount_two_wire P h2 with ⟨d, σ, y₂, hσ, hy₂, hwire⟩
    rcases hwire ⟨τ + 1, Nat.lt_succ_self _⟩ with hzero | ⟨s, a, b, c, hs, heq⟩
    · exact False.elim (hP hzero)
    -- Every integer root x of P.evalPoly satisfies x = 0 ∨ (x^d + σ) = 0 ∨ y₂.eval x = 0
    -- (and if b = 0, x^d + σ need not vanish; if c = 0, y₂ need not vanish).
    have hroot_cases : ∀ x ∈ intRootSet P.evalPoly,
        x = 0 ∨ (x ^ d + σ = 0 ∧ 1 ≤ b) ∨ (y₂.eval x = 0 ∧ 1 ≤ c) := by
      intro x hx
      have hr : (P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩).eval x = 0 :=
        (mem_intRootSet_iff.mp hx).2
      rw [heq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow] at hr
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
      rcases mul_eq_zero.mp hr with h12 | hc0
      · rcases mul_eq_zero.mp h12 with h1' | hb0
        · rcases mul_eq_zero.mp h1' with hs0 | ha0
          · exact False.elim (hs_ne hs0)
          · exact Or.inl (eq_zero_of_pow_eq_zero ha0)
        · cases b with
          | zero => simp at hb0
          | succ b' => exact Or.inr (Or.inl ⟨eq_zero_of_pow_eq_zero hb0, Nat.succ_pos _⟩)
      · cases c with
        | zero => simp at hc0
        | succ c' => exact Or.inr (Or.inr ⟨eq_zero_of_pow_eq_zero hc0, Nat.succ_pos _⟩)
    -- First handle trivial y₂ cases (y₂ = 0 or y₂ = single monomial)!
    rcases hy₂ with rfl | ⟨s₁, a₁, b₁, hs₁, rfl⟩ | ⟨s₁, s₂, a₁, b₁, a₂, b₂, hs₁, hs₂, rfl⟩
    · -- y₂ = 0: if c ≥ 1 then P.evalPoly = 0, contradiction; else roots in {-1, 0, 1}!
      refine card_le_three_of_subset_triple (a := -1) (b := 0) (c := 1) fun x hx => ?_
      rcases hroot_cases x hx with rfl | ⟨hw0, hb1⟩ | ⟨_, hc1⟩
      · exact Or.inr (Or.inl rfl)
      · by_cases hd0 : d = 0
        · subst hd0
          rcases hσ with rfl | rfl
          · simp at hw0
          · exfalso; apply hP
            change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
            rw [heq]; cases b with | zero => omega | succ b' => simp
        · have habs : x.natAbs ^ d = 1 := by
            rw [← Int.natAbs_pow, show x ^ d = -σ by omega]
            rcases hσ with rfl | rfl <;> rfl
          have := natAbs_eq_one_of_pow_eq_one (by omega) habs; omega
      · exfalso; apply hP
        change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
        rw [heq]; cases c with | zero => omega | succ c' => simp
    · -- y₂ = single monomial C s₁ * X^a₁ * w₁^b₁ -> all roots in {-1, 0, 1}!
      refine card_le_three_of_subset_triple (a := -1) (b := 0) (c := 1) fun x hx => ?_
      have hxs : x = 0 ∨ x ^ d + σ = 0 := by
        rcases hroot_cases x hx with rfl | ⟨hw0, _⟩ | ⟨hy0, _⟩
        · exact Or.inl rfl
        · exact Or.inr hw0
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_add] at hy0
          have hs1_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> decide
          rcases mul_eq_zero.mp hy0 with h1' | h2'
          · rcases mul_eq_zero.mp h1' with hs0 | hxa
            · exact False.elim (hs1_ne hs0)
            · exact Or.inl (eq_zero_of_pow_eq_zero hxa)
          · exact Or.inr (eq_zero_of_pow_eq_zero h2')
      rcases hxs with rfl | hw0
      · exact Or.inr (Or.inl rfl)
      · by_cases hd0 : d = 0
        · subst hd0
          rcases hσ with rfl | rfl
          · simp at hw0
          · -- w₁ = 0 -> if b ≥ 1 or (c ≥ 1 and b₁ ≥ 1) then P.evalPoly = 0!
            rcases hroot_cases x hx with rfl | ⟨_, hb1⟩ | ⟨hy0, hc1⟩
            · exact Or.inr (Or.inl rfl)
            · exfalso; apply hP
              change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
              rw [heq]; cases b with | zero => omega | succ b' => simp
            · cases b₁ with
              | zero =>
                  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                    Polynomial.eval_X, pow_zero, mul_one] at hy0
                  have hs1_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> decide
                  rcases mul_eq_zero.mp hy0 with hs0 | hxa
                  · exact False.elim (hs1_ne hs0)
                  · exact Or.inr (Or.inl (eq_zero_of_pow_eq_zero hxa))
              | succ b1' =>
                  exfalso; apply hP
                  change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
                  rw [heq]; cases c with | zero => omega | succ c' => simp
        · have habs : x.natAbs ^ d = 1 := by
            rw [← Int.natAbs_pow, show x ^ d = -σ by omega]
            rcases hσ with rfl | rfl <;> rfl
          have := natAbs_eq_one_of_pow_eq_one (by omega) habs; omega
    · -- MAIN CASE: y₂ = C s₁ * X^a₁ * w₁^b₁ + C s₂ * X^a₂ * w₁^b₂!
      -- Split on d = 0 (w₁ = 2 or 0) vs d ≥ 1 (w₁ = X^d + σ)!
      by_cases hd0 : d = 0
      · -- Subcase A: d = 0, so w₁ = 1 + σ ∈ {0, 2}!
        subst hd0
        rcases hσ with rfl | rfl
        · -- Subcase A1: w₁ = 2 (has NO integer roots!).
          -- Every root of P.evalPoly is either x = 0 or a root of y₂ = s₁*2^b₁*x^a₁ + s₂*2^b₂*x^a₂!
          -- For any nonzero root x of y₂: 2^b₁ * |x|^a₁ = 2^b₂ * |x|^a₂!
          -- If a₁ = a₂, then b₁ = b₂ and s₁ = -s₂ => y₂ = 0 => P = 0 if c ≥ 1!
          -- Otherwise |x|^|a₁ - a₂| = 2^|b₂ - b₁| (if same side, impossible since 2^u * |x|^v = 1!)
          -- In particular, ALL nonzero roots have THE SAME natAbs `M`!
          by_cases hnon0 : ∃ x₀ ∈ intRootSet P.evalPoly, x₀ ≠ 0
          · rcases hnon0 with ⟨x₀, hx₀, hx₀_ne⟩
            refine card_le_three_of_subset_triple (a := -x₀) (b := 0) (c := x₀) fun x hx => ?_
            by_cases hx_ne : x = 0
            · exact Or.inr (Or.inl hx_ne)
            · -- Both x₀ and x are nonzero roots -> both satisfy y₂.eval = 0!
              have hy_eq : ∀ z ∈ intRootSet P.evalPoly, z ≠ 0 →
                  z.natAbs ^ a₁ * 2 ^ b₁ = z.natAbs ^ a₂ * 2 ^ b₂ := by
                intro z hz hz_ne
                rcases hroot_cases z hz with rfl | ⟨hw0, _⟩ | ⟨hy0, _⟩
                · exact False.elim (hz_ne rfl)
                · simp at hw0
                · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                    Polynomial.eval_pow, Polynomial.eval_X, pow_zero, Polynomial.eval_one] at hy0
                  have heq_int : s₁ * z ^ a₁ * (1 + 1) ^ b₁ = -(s₂ * z ^ a₂ * (1 + 1) ^ b₂) := by
                    linarith
                  have habs := congrArg Int.natAbs heq_int
                  simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at habs
                  have hs1_abs : s₁.natAbs = 1 := by rcases hs₁ with rfl | rfl <;> rfl
                  have hs2_abs : s₂.natAbs = 1 := by rcases hs₂ with rfl | rfl <;> rfl
                  simp only [hs1_abs, hs2_abs, one_mul] at habs
                  simpa using habs
              have h1 := hy_eq x₀ hx₀ hx₀_ne
              have h2 := hy_eq x hx hx_ne
              -- Show a₁ ≠ a₂ (else 2^b₁ = 2^b₂ => b₁ = b₂, and s₁ = -s₂ => y₂ = 0 => P = 0!)
              have ha_ne : a₁ ≠ a₂ := by
                intro ha_eq
                subst ha_eq
                have hpos : 0 < x₀.natAbs ^ a₁ := pow_pos (Int.natAbs_pos.mpr hx₀_ne) a₁
                have hb_eq_pow : 2 ^ b₁ = 2 ^ b₂ := Nat.eq_of_mul_eq_mul_left hpos h1
                have hb_eq : b₁ = b₂ := Nat.pow_right_injective (by norm_num) hb_eq_pow
                subst hb_eq
                rcases hroot_cases x₀ hx₀ with rfl | ⟨hw0, _⟩ | ⟨hy0, hc1⟩
                · exact hx₀_ne rfl
                · simp at hw0
                · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                    Polynomial.eval_pow, Polynomial.eval_X, pow_zero, Polynomial.eval_one] at hy0
                  have hfac : (s₁ + s₂) * (x₀ ^ a₁ * (1 + 1) ^ b₁) = 0 := by linarith
                  have hne' : x₀ ^ a₁ * (1 + 1) ^ b₁ ≠ 0 :=
                    mul_ne_zero (pow_ne_zero a₁ hx₀_ne) (pow_ne_zero b₁ (by norm_num))
                  have hs_sum : s₁ + s₂ = 0 := (mul_eq_zero.mp hfac).resolve_right hne'
                  apply hP
                  change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
                  rw [heq]
                  have hy_zero : Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C 1) ^ b₁ +
                      Polynomial.C s₂ * Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C 1) ^ b₁ = 0 := by
                    have hsum_C : Polynomial.C s₁ + Polynomial.C s₂ = (0 : Polynomial ℤ) := by
                      rw [← map_add, hs_sum, map_zero]
                    calc Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C 1) ^ b₁ +
                          Polynomial.C s₂ * Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C 1) ^ b₁
                        = (Polynomial.C s₁ + Polynomial.C s₂) * (Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C 1) ^ b₁) := by ring
                      _ = 0 := by rw [hsum_C, zero_mul]
                  rw [hy_zero]
                  cases c with | zero => omega | succ c' => simp
              -- Now x.natAbs = x₀.natAbs!
              have habs_eq : x.natAbs = x₀.natAbs := by
                rcases lt_or_gt_of_ne ha_ne with hlt | hgt
                · have h1' : (x₀.natAbs ^ (a₂ - a₁)) * 2 ^ b₂ = 2 ^ b₁ := by
                    have hmul : x₀.natAbs ^ a₁ * (x₀.natAbs ^ (a₂ - a₁) * 2 ^ b₂) = x₀.natAbs ^ a₁ * 2 ^ b₁ := by
                      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact h1.symm
                    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hx₀_ne) a₁) hmul
                  have h2' : (x.natAbs ^ (a₂ - a₁)) * 2 ^ b₂ = 2 ^ b₁ := by
                    have hmul : x.natAbs ^ a₁ * (x.natAbs ^ (a₂ - a₁) * 2 ^ b₂) = x.natAbs ^ a₁ * 2 ^ b₁ := by
                      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact h2.symm
                    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hx_ne) a₁) hmul
                  have hpow_eq : x.natAbs ^ (a₂ - a₁) = x₀.natAbs ^ (a₂ - a₁) :=
                    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b₂) (h2'.trans h1'.symm)
                  exact Nat.pow_left_injective (by omega : a₂ - a₁ ≠ 0) hpow_eq
                · have h1' : (x₀.natAbs ^ (a₁ - a₂)) * 2 ^ b₁ = 2 ^ b₂ := by
                    have hmul : x₀.natAbs ^ a₂ * (x₀.natAbs ^ (a₁ - a₂) * 2 ^ b₁) = x₀.natAbs ^ a₂ * 2 ^ b₂ := by
                      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact h1
                    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hx₀_ne) a₂) hmul
                  have h2' : (x.natAbs ^ (a₁ - a₂)) * 2 ^ b₁ = 2 ^ b₂ := by
                    have hmul : x.natAbs ^ a₂ * (x.natAbs ^ (a₁ - a₂) * 2 ^ b₁) = x.natAbs ^ a₂ * 2 ^ b₂ := by
                      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact h2
                    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hx_ne) a₂) hmul
                  have hpow_eq : x.natAbs ^ (a₁ - a₂) = x₀.natAbs ^ (a₁ - a₂) :=
                    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b₁) (h2'.trans h1'.symm)
                  exact Nat.pow_left_injective (by omega : a₁ - a₂ ≠ 0) hpow_eq
              rcases Int.natAbs_eq_natAbs_iff.mp habs_eq with rfl | rfl
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
          · push Not at hnon0
            refine card_le_three_of_subset_triple (a := -1) (b := 0) (c := 1) fun x hx =>
              Or.inr (Or.inl (hnon0 x hx))
        · -- Subcase A2: w₁ = 1 + (-1) = 0! Then b = 0, and y₂ = s₁*x^a₁*(0^b₁) + s₂*x^a₂*(0^b₂) -> roots in {-1, 0, 1}!
          refine card_le_three_of_subset_triple (a := -1) (b := 0) (c := 1) fun x hx => ?_
          rcases hroot_cases x hx with rfl | ⟨_, hb1⟩ | ⟨hy0, hc1⟩
          · exact Or.inr (Or.inl rfl)
          · exfalso; apply hP
            change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
            rw [heq]; cases b with | zero => omega | succ b' => simp
          · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, pow_zero, Polynomial.eval_one] at hy0
            have h0 : (1 + -1 : ℤ) = 0 := by norm_num
            rw [h0] at hy0
            cases b₁ with
            | zero =>
                cases b₂ with
                | zero =>
                    simp only [pow_zero, mul_one] at hy0
                    by_cases hx0 : x = 0
                    · exact Or.inr (Or.inl hx0)
                    · have heq_int : s₁ * x ^ a₁ = -(s₂ * x ^ a₂) := by linarith
                      have habs := congrArg Int.natAbs heq_int
                      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at habs
                      have hs1_abs : s₁.natAbs = 1 := by rcases hs₁ with rfl | rfl <;> rfl
                      have hs2_abs : s₂.natAbs = 1 := by rcases hs₂ with rfl | rfl <;> rfl
                      simp only [hs1_abs, hs2_abs, one_mul] at habs
                      by_cases ha_eq : a₁ = a₂
                      · subst ha_eq
                        have hs_sum : s₁ + s₂ = 0 := by
                          have : (s₁ + s₂) * x ^ a₁ = 0 := by linarith
                          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero a₁ hx0)
                        exfalso; apply hP
                        change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
                        rw [heq]
                        have hyz : Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C (-1)) ^ 0 +
                            Polynomial.C s₂ * Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C (-1)) ^ 0 = 0 := by
                          simp only [pow_zero, mul_one]
                          have hsum_C : Polynomial.C s₁ + Polynomial.C s₂ = (0 : Polynomial ℤ) := by
                            rw [← map_add, hs_sum, map_zero]
                          calc Polynomial.C s₁ * Polynomial.X ^ a₁ + Polynomial.C s₂ * Polynomial.X ^ a₁
                              = (Polynomial.C s₁ + Polynomial.C s₂) * Polynomial.X ^ a₁ := by ring
                            _ = 0 := by rw [hsum_C, zero_mul]
                        rw [hyz]; cases c with | zero => omega | succ c' => simp
                      · rcases lt_or_gt_of_ne ha_eq with hlt | hgt
                        · have hpow : x.natAbs ^ (a₂ - a₁) = 1 := by
                            have hmul : x.natAbs ^ a₁ * x.natAbs ^ (a₂ - a₁) = x.natAbs ^ a₁ * 1 := by
                              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]; exact habs.symm
                            exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hx0) a₁) hmul
                          have := natAbs_eq_one_of_pow_eq_one (by omega) hpow; omega
                        · have hpow : x.natAbs ^ (a₁ - a₂) = 1 := by
                            have hmul : x.natAbs ^ a₂ * x.natAbs ^ (a₁ - a₂) = x.natAbs ^ a₂ * 1 := by
                              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]; exact habs
                            exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hx0) a₂) hmul
                          have := natAbs_eq_one_of_pow_eq_one (by omega) hpow; omega
                | succ b2' =>
                    simp only [pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero] at hy0
                    have hs1_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> decide
                    rcases mul_eq_zero.mp hy0 with hs0 | hxa
                    · exact False.elim (hs1_ne hs0)
                    · exact Or.inr (Or.inl (eq_zero_of_pow_eq_zero hxa))
            | succ b1' =>
                cases b₂ with
                | zero =>
                    simp only [pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add] at hy0
                    have hs2_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> decide
                    rcases mul_eq_zero.mp hy0 with hs0 | hxa
                    · exact False.elim (hs2_ne hs0)
                    · exact Or.inr (Or.inl (eq_zero_of_pow_eq_zero hxa))
                | succ b2' =>
                    exfalso; apply hP
                    change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
                    rw [heq]
                    have hyz : Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ 0 + Polynomial.C (-1)) ^ (b1' + 1) +
                        Polynomial.C s₂ * Polynomial.X ^ a₂ * (Polynomial.X ^ 0 + Polynomial.C (-1)) ^ (b2' + 1) = 0 := by
                      simp
                    rw [hyz]; cases c with | zero => omega | succ c' => simp
      · -- Subcase B: d ≥ 1! Here w₁ = X^d + σ and `gcd(x, x^d + σ) = 1` for EVERY x : ℤ!
        have hd1 : 1 ≤ d := by omega
        -- Crucial case split: either a₁ = a₂ AND d = 1 (in which case ALL roots lie in {0, -σ, -2*σ}!),
        -- OR all roots lie in {-1, 0, 1}!
        by_cases hspec : a₁ = a₂ ∧ d = 1
        · rcases hspec with ⟨ha_eq, rfl⟩
          subst ha_eq
          refine card_le_three_of_subset_triple (a := 0) (b := -σ) (c := -(2 * σ)) fun x hx => ?_
          rcases hroot_cases x hx with rfl | ⟨hw0, _⟩ | ⟨hy0, hc1⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by simp only [pow_one] at hw0; omega))
          · by_cases hx0 : x = 0
            · exact Or.inl hx0
            · by_cases hw0 : x + σ = 0
              · exact Or.inr (Or.inl (by omega))
              · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X, pow_one] at hy0
                have heq_int : s₁ * x ^ a₁ * (x + σ) ^ b₁ = -(s₂ * x ^ a₁ * (x + σ) ^ b₂) := by
                  linarith
                have habs := congrArg Int.natAbs heq_int
                simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at habs
                have hs1_abs : s₁.natAbs = 1 := by rcases hs₁ with rfl | rfl <;> rfl
                have hs2_abs : s₂.natAbs = 1 := by rcases hs₂ with rfl | rfl <;> rfl
                simp only [hs1_abs, hs2_abs, one_mul] at habs
                have hxpos : 0 < x.natAbs ^ a₁ := pow_pos (Int.natAbs_pos.mpr hx0) a₁
                have hwb : (x + σ).natAbs ^ b₁ = (x + σ).natAbs ^ b₂ :=
                  Nat.eq_of_mul_eq_mul_left hxpos habs
                by_cases hb_eq : b₁ = b₂
                · subst hb_eq
                  have hs_sum : s₁ + s₂ = 0 := by
                    have hfac : (s₁ + s₂) * (x ^ a₁ * (x + σ) ^ b₁) = 0 := by linarith
                    exact (mul_eq_zero.mp hfac).resolve_right
                      (mul_ne_zero (pow_ne_zero a₁ hx0) (pow_ne_zero b₁ hw0))
                  exfalso; apply hP
                  change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
                  rw [heq]
                  have hyz : Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ 1 + Polynomial.C σ) ^ b₁ +
                      Polynomial.C s₂ * Polynomial.X ^ a₁ * (Polynomial.X ^ 1 + Polynomial.C σ) ^ b₁ = 0 := by
                    have hsum_C : Polynomial.C s₁ + Polynomial.C s₂ = (0 : Polynomial ℤ) := by
                      rw [← map_add, hs_sum, map_zero]
                    calc Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ 1 + Polynomial.C σ) ^ b₁ +
                          Polynomial.C s₂ * Polynomial.X ^ a₁ * (Polynomial.X ^ 1 + Polynomial.C σ) ^ b₁
                        = (Polynomial.C s₁ + Polynomial.C s₂) * (Polynomial.X ^ a₁ * (Polynomial.X ^ 1 + Polynomial.C σ) ^ b₁) := by ring
                      _ = 0 := by rw [hsum_C, zero_mul]
                  rw [hyz]; cases c with | zero => omega | succ c' => simp
                · have hw_abs1 : (x + σ).natAbs = 1 := by
                    rcases lt_or_gt_of_ne hb_eq with hlt | hgt
                    · have hpow : (x + σ).natAbs ^ (b₂ - b₁) = 1 := by
                        have hmul : (x + σ).natAbs ^ b₁ * (x + σ).natAbs ^ (b₂ - b₁) =
                            (x + σ).natAbs ^ b₁ * 1 := by
                          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]; exact hwb.symm
                        exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hw0) b₁) hmul
                      exact natAbs_eq_one_of_pow_eq_one (by omega) hpow
                    · have hpow : (x + σ).natAbs ^ (b₁ - b₂) = 1 := by
                        have hmul : (x + σ).natAbs ^ b₂ * (x + σ).natAbs ^ (b₁ - b₂) =
                            (x + σ).natAbs ^ b₂ * 1 := by
                          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]; exact hwb
                        exact Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hw0) b₂) hmul
                      exact natAbs_eq_one_of_pow_eq_one (by omega) hpow
                  rcases hσ with rfl | rfl <;> omega
        · -- Generic Subcase B: ¬(a₁ = a₂ ∧ d = 1) -> EVERY integer root lies in {-1, 0, 1}!
          refine card_le_three_of_subset_triple (a := -1) (b := 0) (c := 1) fun x hx => ?_
          rcases hroot_cases x hx with rfl | ⟨hw0, _⟩ | ⟨hy0, hc1⟩
          · exact Or.inr (Or.inl rfl)
          · have habs : x.natAbs ^ d = 1 := by
              rw [← Int.natAbs_pow, show x ^ d = -σ by omega]
              rcases hσ with rfl | rfl <;> rfl
            have := natAbs_eq_one_of_pow_eq_one hd1 habs; omega
          · by_cases hx0 : x = 0
            · exact Or.inr (Or.inl hx0)
            · by_cases hw0 : x ^ d + σ = 0
              · have habs : x.natAbs ^ d = 1 := by
                  rw [← Int.natAbs_pow, show x ^ d = -σ by omega]
                  rcases hσ with rfl | rfl <;> rfl
                have := natAbs_eq_one_of_pow_eq_one hd1 habs; omega
              · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X] at hy0
                have heq_int : s₁ * x ^ a₁ * (x ^ d + σ) ^ b₁ =
                    -(s₂ * x ^ a₂ * (x ^ d + σ) ^ b₂) := by linarith
                have habs := congrArg Int.natAbs heq_int
                simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at habs
                have hs1_abs : s₁.natAbs = 1 := by rcases hs₁ with rfl | rfl <;> rfl
                have hs2_abs : s₂.natAbs = 1 := by rcases hs₂ with rfl | rfl <;> rfl
                simp only [hs1_abs, hs2_abs, one_mul] at habs
                set A := x.natAbs
                set B := (x ^ d + σ).natAbs
                have hA_pos : 0 < A := Int.natAbs_pos.mpr hx0
                have hB_pos : 0 < B := Int.natAbs_pos.mpr hw0
                have hcop : Nat.Coprime A B := coprime_x_pow_add_sign x d hd1 σ hσ
                -- Case 1: a₁ = a₂ (so by ¬hspec, d ≥ 2!)
                by_cases ha_eq : a₁ = a₂
                · subst ha_eq
                  have hd2 : 2 ≤ d := by omega
                  have hwb : B ^ b₁ = B ^ b₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hA_pos a₁) habs
                  by_cases hb_eq : b₁ = b₂
                  · subst hb_eq
                    have hs_sum : s₁ + s₂ = 0 := by
                      have hfac : (s₁ + s₂) * (x ^ a₁ * (x ^ d + σ) ^ b₁) = 0 := by linarith
                      exact (mul_eq_zero.mp hfac).resolve_right
                        (mul_ne_zero (pow_ne_zero a₁ hx0) (pow_ne_zero b₁ hw0))
                    exfalso; apply hP
                    change P.evalWire ⟨τ + 1, Nat.lt_succ_self _⟩ = 0
                    rw [heq]
                    have hyz : Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁ +
                        Polynomial.C s₂ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁ = 0 := by
                      have hsum_C : Polynomial.C s₁ + Polynomial.C s₂ = (0 : Polynomial ℤ) := by
                        rw [← map_add, hs_sum, map_zero]
                      calc Polynomial.C s₁ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁ +
                            Polynomial.C s₂ * Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁
                          = (Polynomial.C s₁ + Polynomial.C s₂) * (Polynomial.X ^ a₁ * (Polynomial.X ^ d + Polynomial.C σ) ^ b₁) := by ring
                        _ = 0 := by rw [hsum_C, zero_mul]
                    rw [hyz]; cases c with | zero => omega | succ c' => simp
                  · have hB1 : B = 1 := by
                      rcases lt_or_gt_of_ne hb_eq with hlt | hgt
                      · have hpow : B ^ (b₂ - b₁) = 1 := by
                          have hmul : B ^ b₁ * B ^ (b₂ - b₁) = B ^ b₁ * 1 := by
                            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]; exact hwb.symm
                          exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos b₁) hmul
                        exact natAbs_eq_one_of_pow_eq_one (by omega) hpow
                      · have hpow : B ^ (b₁ - b₂) = 1 := by
                          have hmul : B ^ b₂ * B ^ (b₁ - b₂) = B ^ b₂ * 1 := by
                            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]; exact hwb
                          exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos b₂) hmul
                        exact natAbs_eq_one_of_pow_eq_one (by omega) hpow
                    -- B = |x^d + σ| = 1 with d ≥ 2 and x ≠ 0 => |x^d| ≤ 2 => |x| = 1!
                    have hA1 : A = 1 := by
                      by_contra hne1
                      have hA2 : 2 ≤ A := by omega
                      have hAd : 4 ≤ A ^ d := calc 4 = 2 ^ 2 := by norm_num
                        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
                        _ ≤ A ^ d := Nat.pow_le_pow_left hA2 d
                      have hxd_abs : (x ^ d).natAbs = A ^ d := Int.natAbs_pow x d
                      have hB_ge : (x ^ d + σ).natAbs ≥ 3 := by
                        rcases hσ with rfl | rfl <;> omega
                      omega
                    omega
                · -- Case 2: a₁ ≠ a₂! Use gcd(A, B) = 1 to force A = 1!
                  have hA1 : A = 1 := by
                    rcases lt_or_gt_of_ne ha_eq with hlt | hgt
                    · -- a₁ < a₂: B^b₁ = A^(a₂ - a₁) * B^b₂
                      have h1 : B ^ b₁ = A ^ (a₂ - a₁) * B ^ b₂ := by
                        have hmul : A ^ a₁ * B ^ b₁ = A ^ a₁ * (A ^ (a₂ - a₁) * B ^ b₂) := by
                          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact habs
                        exact Nat.eq_of_mul_eq_mul_left (pow_pos hA_pos a₁) hmul
                      by_cases hb_le : b₂ ≤ b₁
                      · have h2 : A ^ (a₂ - a₁) = B ^ (b₁ - b₂) := by
                          have hmul : B ^ b₂ * A ^ (a₂ - a₁) = B ^ b₂ * B ^ (b₁ - b₂) := by
                            rw [← pow_add, Nat.add_sub_of_le hb_le, mul_comm]; exact h1.symm
                          exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos b₂) hmul
                        exact natAbs_eq_one_of_coprime_pow_eq hcop (by omega) h2
                      · have h2 : A ^ (a₂ - a₁) * B ^ (b₂ - b₁) = 1 := by
                          have hmul : B ^ b₁ * (A ^ (a₂ - a₁) * B ^ (b₂ - b₁)) = B ^ b₁ * 1 := by
                            have : B ^ b₁ * (A ^ (a₂ - a₁) * B ^ (b₂ - b₁)) =
                                A ^ (a₂ - a₁) * (B ^ b₁ * B ^ (b₂ - b₁)) := by ring
                            rw [this, ← pow_add, Nat.add_sub_of_le (by omega), mul_one]; exact h1.symm
                          exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos b₁) hmul
                        have hAp : A ^ (a₂ - a₁) = 1 := Nat.eq_one_of_mul_eq_one_right h2
                        exact natAbs_eq_one_of_pow_eq_one (by omega) hAp
                    · -- a₂ < a₁: A^(a₁ - a₂) * B^b₁ = B^b₂
                      have h1 : A ^ (a₁ - a₂) * B ^ b₁ = B ^ b₂ := by
                        have hmul : A ^ a₂ * (A ^ (a₁ - a₂) * B ^ b₁) = A ^ a₂ * B ^ b₂ := by
                          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact habs
                        exact Nat.eq_of_mul_eq_mul_left (pow_pos hA_pos a₂) hmul
                      by_cases hb_le : b₁ ≤ b₂
                      · have h2 : A ^ (a₁ - a₂) = B ^ (b₂ - b₁) := by
                          have hmul : B ^ b₁ * A ^ (a₁ - a₂) = B ^ b₁ * B ^ (b₂ - b₁) := by
                            rw [← pow_add, Nat.add_sub_of_le hb_le, mul_comm]; exact h1
                          exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos b₁) hmul
                        exact natAbs_eq_one_of_coprime_pow_eq hcop (by omega) h2
                      · have h2 : A ^ (a₁ - a₂) * B ^ (b₁ - b₂) = 1 := by
                          have hmul : B ^ b₂ * (A ^ (a₁ - a₂) * B ^ (b₁ - b₂)) = B ^ b₂ * 1 := by
                            have : B ^ b₂ * (A ^ (a₁ - a₂) * B ^ (b₁ - b₂)) =
                                A ^ (a₁ - a₂) * (B ^ b₂ * B ^ (b₁ - b₂)) := by ring
                            rw [this, ← pow_add, Nat.add_sub_of_le (by omega), mul_one]; exact h1
                          exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos b₂) hmul
                        have hAp : A ^ (a₁ - a₂) = 1 := Nat.eq_one_of_mul_eq_one_right h2
                        exact natAbs_eq_one_of_pow_eq_one (by omega) hAp
                  omega

/-! ## 5. Sharpness Witness at `A = 3`: `5` Distinct Integer Roots -/

/-- Explicit length-6 constant-free SLP with `addSubCount = 3` computing
`x * ((x^2 - 2)^2 - x^2) = x * (x^2 - 1) * (x^2 - 4)`, which has `5` distinct integer roots
`{-2, -1, 0, 1, 2}`! -/
def addThreeFiveWitness : SLP 6 :=
  -- wire 0 = 1, wire 1 = x
  -- g0 (wire 2): 1 + 1 = 2            [add #1]
  -- g1 (wire 3): x * x = x^2          [mul]
  -- g2 (wire 4): x^2 - 2              [sub #2]
  -- g3 (wire 5): (x^2 - 2)^2          [mul]
  -- g4 (wire 6): (x^2 - 2)^2 - x^2    [sub #3]
  -- g5 (wire 7): x * ((x^2-2)^2-x^2)  [mul]
  SLP.nil
    |>.snoc .add 0 0  -- w2 = 2
    |>.snoc .mul 1 1  -- w3 = x^2
    |>.snoc .sub 3 2  -- w4 = x^2 - 2
    |>.snoc .mul 4 4  -- w5 = (x^2 - 2)^2
    |>.snoc .sub 5 3  -- w6 = (x^2 - 2)^2 - x^2
    |>.snoc .mul 1 6  -- w7 = x * ((x^2 - 2)^2 - x^2)

theorem addThreeFiveWitness_addSubCount : addThreeFiveWitness.addSubCount = 3 := by
  decide

theorem addThreeFiveWitness_evalPoly :
    addThreeFiveWitness.evalPoly =
      Polynomial.X * ((Polynomial.X ^ 2 - 2) ^ 2 - Polynomial.X ^ 2) := by
  have hw0 : addThreeFiveWitness.evalWire ⟨0, by decide⟩ = 1 := rfl
  have hw1 : addThreeFiveWitness.evalWire ⟨1, by decide⟩ = Polynomial.X := rfl
  have hw2 : addThreeFiveWitness.evalWire ⟨2, by decide⟩ = 2 := by
    change (1 : Polynomial ℤ) + 1 = 2; ring
  have hw3 : addThreeFiveWitness.evalWire ⟨3, by decide⟩ = Polynomial.X ^ 2 := by
    change Polynomial.X * Polynomial.X = Polynomial.X ^ 2; ring
  have hw4 : addThreeFiveWitness.evalWire ⟨4, by decide⟩ = Polynomial.X ^ 2 - 2 := by
    change addThreeFiveWitness.evalWire ⟨3, by decide⟩ -
      addThreeFiveWitness.evalWire ⟨2, by decide⟩ = Polynomial.X ^ 2 - 2
    rw [hw3, hw2]
  have hw5 : addThreeFiveWitness.evalWire ⟨5, by decide⟩ = (Polynomial.X ^ 2 - 2) ^ 2 := by
    change addThreeFiveWitness.evalWire ⟨4, by decide⟩ *
      addThreeFiveWitness.evalWire ⟨4, by decide⟩ = (Polynomial.X ^ 2 - 2) ^ 2
    rw [hw4]; ring
  have hw6 : addThreeFiveWitness.evalWire ⟨6, by decide⟩ =
      (Polynomial.X ^ 2 - 2) ^ 2 - Polynomial.X ^ 2 := by
    change addThreeFiveWitness.evalWire ⟨5, by decide⟩ -
      addThreeFiveWitness.evalWire ⟨3, by decide⟩ =
      (Polynomial.X ^ 2 - 2) ^ 2 - Polynomial.X ^ 2
    rw [hw5, hw3]
  change addThreeFiveWitness.evalWire ⟨1, by decide⟩ *
    addThreeFiveWitness.evalWire ⟨6, by decide⟩ =
    Polynomial.X * ((Polynomial.X ^ 2 - 2) ^ 2 - Polynomial.X ^ 2)
  rw [hw1, hw6]

theorem addThreeFiveWitness_five_roots :
    addThreeFiveWitness.evalPoly ≠ 0 ∧ 5 ≤ intRootCount addThreeFiveWitness.evalPoly := by
  have hne : addThreeFiveWitness.evalPoly ≠ 0 := by
    intro h0
    have hval := congrArg (Polynomial.eval 3) h0
    rw [addThreeFiveWitness_evalPoly] at hval
    norm_num at hval
  refine ⟨hne, ?_⟩
  have hsub : ({-2, -1, 0, 1, 2} : Finset ℤ) ⊆ intRootSet addThreeFiveWitness.evalPoly := by
    intro r hr
    rw [mem_intRootSet_iff]
    refine ⟨hne, ?_⟩
    rw [Polynomial.IsRoot.def, addThreeFiveWitness_evalPoly]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcard : ({-2, -1, 0, 1, 2} : Finset ℤ).card = 5 := by decide
  rw [← hcard]
  exact Finset.card_le_card hsub

end Research.PvsNP.Tau
