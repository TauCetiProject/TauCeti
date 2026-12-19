/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ConjExponents

/-!
# Estimates and identities for Hölder conjugate exponents

Every pair `(p, q)` of Hölder conjugate exponents has `2 ≤ max p q`, since `p, q < 2` would give
`1 = p⁻¹ + q⁻¹ > 2⁻¹ + 2⁻¹ = 1` (`Real.HolderConjugate.two_le_max`,
`NNReal.HolderConjugate.two_le_max`). Equivalently, `2 ≤ max p (p / (p - 1))` for `1 < p < ∞`
(`Real.two_le_max_div_sub_one`, `ENNReal.two_le_max_toReal_div_toReal_sub_one`).

The maximum of `p` and its conjugate exponent is the conjugate exponent for `1 < p ≤ 2`
and is `p` for `2 ≤ p` (`Real.max_conjExponent_of_le_two`,
`Real.max_conjExponent_of_two_le`). The conjugate exponent is strictly below `2` if `p > 2`
(`Real.conjExponent_lt_two`, `ENNReal.conjExponent_lt_two`).
Subtracting one from the conjugate gives `(p - 1)⁻¹`
(`Real.conjExponent_sub_one`).

In addition, a natural number `n` that has a Hölder conjugate exponent satisfies `2 ≤ n`, since
Hölder conjugate exponents are greater than one (`Real.HolderConjugate.two_le_of_natCast`,
`NNReal.HolderConjugate.two_le_of_natCast`). This is how the dimension bound `2 ≤ n` is read off
the Sobolev exponent `n / (n - 1)` of the Gagliardo–Nirenberg–Sobolev inequality.

Finally, an exponent `p` in `ℝ≥0∞` with `1 / 2 < 1 / p < 1` has `1 < p` and Hölder conjugate
exponent `2 < q` (`ENNReal.one_lt_toNNReal_and_two_lt_conjExponent`).
-/

public section

open scoped ENNReal NNReal

/-- At least one of two real Hölder conjugate exponents is at least `2`. -/
theorem Real.HolderConjugate.two_le_max {p q : ℝ} (h : p.HolderConjugate q) : 2 ≤ max p q := by
  by_contra! hpq
  rw [max_lt_iff] at hpq
  have hlt : (2 : ℝ)⁻¹ + 2⁻¹ < p⁻¹ + q⁻¹ :=
    add_lt_add (inv_strictAnti₀ h.pos hpq.1) (inv_strictAnti₀ h.symm.pos hpq.2)
  rw [← one_div, add_halves, h.inv_add_inv_eq_one] at hlt
  exact lt_irrefl 1 hlt

/-- At least one of two nonnegative real Hölder conjugate exponents is at least `2`. -/
theorem NNReal.HolderConjugate.two_le_max {p q : ℝ≥0} (h : p.HolderConjugate q) : 2 ≤ max p q := by
  exact_mod_cast h.coe.two_le_max

/-- For `1 < p`, at least one of `p` and its conjugate exponent `p / (p - 1)` is at least `2`. -/
theorem Real.two_le_max_div_sub_one {p : ℝ} (hp : 1 < p) : 2 ≤ max p (p / (p - 1)) :=
  (Real.HolderConjugate.conjExponent hp).two_le_max

/-- For an exponent between one and two, the conjugate exponent is the larger one. -/
theorem Real.max_conjExponent_of_le_two {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2) :
    max p (Real.conjExponent p) = Real.conjExponent p := by
  apply max_eq_right
  rw [Real.conjExponent, le_div_iff₀ (by linarith : 0 < p - 1)]
  nlinarith

/-- An exponent at least two is at least its conjugate exponent. -/
theorem Real.max_conjExponent_of_two_le {p : ℝ} (h₂ : 2 ≤ p) :
    max p (Real.conjExponent p) = p := by
  apply max_eq_left
  rw [Real.conjExponent, div_le_iff₀ (by linarith : 0 < p - 1)]
  nlinarith

/-- The conjugate exponent of a real exponent strictly above two is strictly below two. -/
theorem Real.conjExponent_lt_two {p : ℝ} (hp : 2 < p) : conjExponent p < 2 := by
  rw [Real.conjExponent, div_lt_iff₀ (by linarith)]
  linarith

/-- The conjugate exponent of an extended nonnegative exponent above two is below two. -/
theorem ENNReal.conjExponent_lt_two {p : ℝ≥0∞} (hp : 2 < p) : conjExponent p < 2 := by
  have hsub : 1 < p - 1 := (cancel_of_ne one_ne_top).lt_tsub_iff_right.mpr
    (by simpa only [one_add_one_eq_two] using hp)
  simpa only [conjExponent, one_add_one_eq_two] using
    ENNReal.add_lt_add_left one_ne_top (ENNReal.inv_lt_one.mpr hsub)

/-- The conjugate exponent minus one is the reciprocal of the original exponent minus one. -/
theorem Real.conjExponent_sub_one {p : ℝ} (hp : 1 < p) :
    Real.conjExponent p - 1 = (p - 1)⁻¹ := by
  have h := (Real.HolderConjugate.conjExponent hp).sub_one_mul_conj
  rw [inv_eq_one_div]
  apply (eq_div_iff (by linarith : p - 1 ≠ 0)).2
  nlinarith

/-- For `1 < p < ∞` in `ℝ≥0∞`, at least one of `p.toReal` and `p.toReal / (p.toReal - 1)` is at
least `2`. -/
theorem ENNReal.two_le_max_toReal_div_toReal_sub_one {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    2 ≤ max p.toReal (p.toReal / (p.toReal - 1)) :=
  Real.two_le_max_div_sub_one (by simpa using ENNReal.toReal_strict_mono hp hp1)

/-- A natural number with a real Hölder conjugate exponent is at least two. -/
theorem Real.HolderConjugate.two_le_of_natCast {n : ℕ} {q : ℝ}
    (h : (n : ℝ).HolderConjugate q) : 2 ≤ n := by
  exact_mod_cast h.lt

/-- A natural number with a nonnegative real Hölder conjugate exponent is at least two. -/
theorem NNReal.HolderConjugate.two_le_of_natCast {n : ℕ} {q : ℝ≥0}
    (h : (n : ℝ≥0).HolderConjugate q) : 2 ≤ n := by
  exact_mod_cast h.lt

/-- An exponent `p` in `ℝ≥0∞` with `1 / 2 < 1 / p < 1` has `1 < p` and Hölder conjugate exponent
`2 < q`. -/
theorem ENNReal.one_lt_toNNReal_and_two_lt_conjExponent {p : ℝ≥0∞} (hp₁ : 2⁻¹ < p.toReal⁻¹)
    (hp₂ : p.toReal⁻¹ < 1) : 1 < p.toNNReal ∧ 2 < p.toNNReal.conjExponent := by
  have hp₀ : 1 < p.toNNReal := by
    have hpos : 0 < p.toReal⁻¹ := (by norm_num : (0 : ℝ) < 2⁻¹).trans hp₁
    rw [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal]
    simpa using (inv_lt_inv₀ (inv_pos.mp hpos) one_pos).mp (by simpa using hp₂)
  have hconj := NNReal.HolderConjugate.conjExponent hp₀
  have hq_inv : ((p.toNNReal.conjExponent : ℝ≥0) : ℝ)⁻¹ = 1 - p.toReal⁻¹ := by
    have h' := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hconj.inv_add_inv_eq_one
    push_cast at h'
    linarith
  have hq_pos : (0 : ℝ) < (p.toNNReal.conjExponent : ℝ) := by exact_mod_cast hconj.symm.pos
  have : ((p.toNNReal.conjExponent : ℝ≥0) : ℝ)⁻¹ < 2⁻¹ := by rw [hq_inv]; linarith
  exact ⟨hp₀, by exact_mod_cast (inv_lt_inv₀ hq_pos (by norm_num)).mp this⟩
