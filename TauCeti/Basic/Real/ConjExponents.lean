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
(`Real.conjExponent_lt_two`). Subtracting one from the conjugate gives `(p - 1)⁻¹`
(`Real.conjExponent_sub_one`). For `0 < a < p`, the exponents `p / a` and `p / (p - a)` are
conjugate (`Real.HolderConjugate.div_div_sub`); for `a = 2` and `p = n > 2` this is the pair that
pairs a potential in `L^{n/2}` with the square of a function in the critical Sobolev space
`L^{2n/(n-2)}`. For `0 < p < a` there is a corresponding relation below one,
`1 + (p / (a - p))⁻¹ = (p / a)⁻¹` (`Real.HolderTriple.one_div_sub_div`).

For `0 < s < 1`, two conjugate exponents can be lowered to exponents `1 < α` and `1 ≤ β` with
`α⁻¹ + β⁻¹ = 1 + s` (`Real.HolderConjugate.exists_inv_add_inv_eq_one_add`).

In addition, a natural number `n` that has a Hölder conjugate exponent satisfies `2 ≤ n`, since
Hölder conjugate exponents are greater than one (`Real.HolderConjugate.two_le_of_natCast`,
`NNReal.HolderConjugate.two_le_of_natCast`). This is how the dimension bound `2 ≤ n` is read off
the Sobolev exponent `n / (n - 1)` of the Gagliardo–Nirenberg–Sobolev inequality.

Finally, an exponent `p` in `ℝ≥0∞` with `1 / 2 < 1 / p < 1` has `1 < p` and Hölder conjugate
exponent `2 < q` (`ENNReal.one_lt_toNNReal_and_two_lt_conjExponent`), and the conjugate exponent
`1 + (p - 1)⁻¹` of every `p` in `ℝ≥0∞` is at least one (`ENNReal.one_le_conjExponent`),
registered as the instance `ENNReal.fact_one_le_conjExponent`.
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

/-- The conjugate exponent minus one is the reciprocal of the original exponent minus one. -/
theorem Real.conjExponent_sub_one {p : ℝ} (hp : 1 < p) :
    Real.conjExponent p - 1 = (p - 1)⁻¹ := by
  have h := (Real.HolderConjugate.conjExponent hp).sub_one_mul_conj
  rw [inv_eq_one_div]
  apply (eq_div_iff (by linarith : p - 1 ≠ 0)).2
  nlinarith

/-- For `0 < a < p`, the exponents `p / a` and `p / (p - a)` are Hölder conjugate. -/
theorem Real.HolderConjugate.div_div_sub {a p : ℝ} (ha : 0 < a) (hp : a < p) :
    (p / a).HolderConjugate (p / (p - a)) := by
  have hpa : p - a ≠ 0 := (sub_pos.2 hp).ne'
  exact (Real.holderConjugate_iff_eq_conjExponent ((one_lt_div ha).2 hp)).2 (by field_simp)

/-- For `0 < p < a`, the exponents `1`, `p / (a - p)` and `p / a` form a Hölder triple. Its last
exponent is below one. -/
theorem Real.HolderTriple.one_div_sub_div {a p : ℝ} (hp : 0 < p) (ha : p < a) :
    Real.HolderTriple 1 (p / (a - p)) (p / a) where
  inv_add_inv_eq_inv := by
    rw [inv_one, inv_div, inv_div, sub_div, div_self hp.ne', add_sub_cancel]
  left_pos := one_pos
  right_pos := div_pos hp (sub_pos.2 ha)

/-- For real Hölder conjugate exponents `p` and `q` and `0 < s < 1` there are `1 < α < p` and
`1 ≤ β < q` with `α⁻¹ + β⁻¹ = 1 + s`. -/
theorem Real.HolderConjugate.exists_inv_add_inv_eq_one_add {p q s : ℝ} (h : p.HolderConjugate q)
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ α β : ℝ, 1 < α ∧ α < p ∧ 1 ≤ β ∧ β < q ∧ α⁻¹ + β⁻¹ = 1 + s := by
  have hpq := h.inv_add_inv_eq_one
  have hp : 0 < p⁻¹ := inv_pos.2 h.pos
  obtain ⟨a, ha, ha'⟩ := exists_between (show max p⁻¹ s < min 1 (p⁻¹ + s) from
    max_lt (lt_min (inv_lt_one_of_one_lt₀ h.lt) (by linarith)) (lt_min hs₁ (by linarith)))
  simp only [max_lt_iff, lt_min_iff] at ha ha'
  exact ⟨a⁻¹, (1 + s - a)⁻¹, (one_lt_inv₀ (hs₀.trans ha.2)).2 ha'.1,
    inv_lt_of_inv_lt₀ h.pos ha.1, (one_le_inv₀ (by linarith)).2 (by linarith),
    inv_lt_of_inv_lt₀ h.symm.pos (by linarith), by simp⟩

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

/-- The conjugate exponent `1 + (p - 1)⁻¹` of every `p` in `ℝ≥0∞` is at least one. -/
theorem ENNReal.one_le_conjExponent (p : ℝ≥0∞) : 1 ≤ p.conjExponent := by
  rw [ENNReal.conjExponent]
  exact le_self_add

/-- The conjugate exponent of every `p` in `ℝ≥0∞` is at least one, as a `Fact` instance, so that
`PiLp p.conjExponent` and `lp _ p.conjExponent` are normed spaces. -/
instance ENNReal.fact_one_le_conjExponent (p : ℝ≥0∞) : Fact (1 ≤ p.conjExponent) :=
  ⟨ENNReal.one_le_conjExponent p⟩
