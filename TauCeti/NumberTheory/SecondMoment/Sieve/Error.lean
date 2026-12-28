/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# Numerical bounds for sieve errors

The exponential bound controls the accumulation of a small error at finitely
many places. The polynomial bound combines the mass and error contributions.

Adapted from `one_add_inv_pow_ten_pow_le` and
`one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four` in
`New/Spanning/MainTerm/EnergyEstimate.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, from lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.SecondMoment

/-- At most `b / 1000` factors of `1 + b⁻¹⁰` contribute at most `1 + b⁻⁹` in total. -/
theorem one_add_inv_pow_ten_pow_le_one_add_inv_pow_nine {b : ℝ} {f : ℕ}
    (hf : (f : ℝ) ≤ b / 1000) :
    (1 + b⁻¹ ^ 10) ^ f ≤ 1 + b⁻¹ ^ 9 := by
  have hb0 : 0 ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) f]
  by_cases hb1 : 1 ≤ b
  swap
  · have hf0 : f = 0 := by
      by_contra h
      have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      linarith
    rw [hf0, pow_zero]
    exact le_add_of_nonneg_right (pow_nonneg (inv_nonneg.mpr hb0) _)
  have hpow : b⁻¹ ^ 9 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb1)
  let u := b⁻¹ ^ 9 / 1000
  have hu : 0 ≤ u := by positivity
  have hsmall : u ≤ 1 / 2 := by dsimp [u]; linarith
  have hlog : Real.log (1 + b⁻¹ ^ 10) ≤ b⁻¹ ^ 10 :=
    Real.log_one_add_le_self (by linarith [show 0 ≤ b⁻¹ ^ 10 by positivity])
  have hf' : (f : ℝ) * b⁻¹ ^ 10 ≤ u := by
    refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_
    dsimp [u]
    rw [inv_pow, inv_pow]
    field_simp
  refine (pow_le_one_add_two_mul_of_log_le hlog hf' hu hsmall).trans ?_
  dsimp [u]
  linarith [show 0 ≤ b⁻¹ ^ 9 by positivity]

/-- For `0 ≤ u ≤ 1/10`, the mass factors and additive sieve error are bounded by `1 + u⁴`. -/
theorem one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four {u : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 1 / 10) :
    (1 + u ^ 6) * ((1 + u ^ 9) ^ 2 * (1 + u ^ 6) + u ^ 10) ≤ 1 + u ^ 4 := by
  have hu1 : u ≤ 1 := by linarith
  let s := u ^ 4 / 100
  have hs1 : s ≤ 1 := by
    dsimp [s]
    linarith [pow_le_one₀ hu hu1 (n := 4)]
  have h6 : u ^ 6 ≤ s := calc
    u ^ 6 = u ^ 4 * u ^ 2 := by ring
    _ ≤ u ^ 4 * (1 / 100) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ hu hu' 2).trans (by norm_num)
    _ = s := by dsimp only [s]; ring
  have h9 : u ^ 9 ≤ s := (pow_le_pow_of_le_one hu hu1 (by decide)).trans h6
  have h10 : u ^ 10 ≤ s := (pow_le_pow_of_le_one hu hu1 (by decide)).trans h6
  calc
    _ ≤ (1 + s) * ((1 + s) ^ 2 * (1 + s) + s) := by gcongr
    _ = 1 + s * (5 + 7 * s + 4 * s ^ 2 + s ^ 3) := by ring
    _ ≤ 1 + s * (5 + 7 * 1 + 4 * 1 ^ 2 + 1 ^ 3) := by gcongr
    _ ≤ _ := by
      have h4 : 0 ≤ u ^ 4 := by positivity
      dsimp only [s]
      linarith only [h4]

end TauCeti.SecondMoment
