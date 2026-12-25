/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Error in the binomial approximation to the exponential

For a step size `0 ≤ u < 1`, the error between `exp (-(m * u))` and `(1 - u) ^ m` is at most
`m * u ^ 2 / (1 - u)`. Taking `u = t / m` gives a uniform error estimate for bounded `t ≥ 0`.
Enlarging the rate from `u` to `u / (1 - u)` gives a lower bound without an error term:
`exp (-(m * (u / (1 - u)))) ≤ (1 - u) ^ m` for every real `u < 1`
(`Real.exp_neg_mul_div_one_sub_le_one_sub_pow`).
-/

public section

namespace Real

/-- The error in approximating `exp (-(m * u))` by `(1 - u) ^ m` for a nonnegative step
`u < 1` is bounded by `m * u ^ 2 / (1 - u)`. -/
theorem exp_neg_mul_sub_one_sub_pow_le {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (m : ℕ) :
    exp (-(m * u)) - (1 - u) ^ m ≤ m * u ^ 2 / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu₁
  have hlog : log (1 - u) ≤ -u := by linarith [log_le_sub_one_of_pos hpos]
  have hgap : -u - log (1 - u) ≤ u ^ 2 / (1 - u) := by
    have h := one_sub_inv_le_log_of_pos hpos
    rw [show 1 - (1 - u)⁻¹ = -u - u ^ 2 / (1 - u) by field_simp; ring] at h
    linarith
  have ha : (m : ℝ) * (-u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (neg_nonpos.2 hu)
  have hba := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
  calc
    exp (-(m * u)) - (1 - u) ^ m = exp (m * (-u)) - exp (m * log (1 - u)) := by
      rw [mul_neg, exp_natCast_mul m (log _), exp_log hpos]
    _ ≤ m * (-u - log (1 - u)) := by
      rw [mul_sub]
      simpa only [exp_zero, one_mul, abs_of_nonneg (sub_nonneg.mpr hba)] using
        (le_abs_self _).trans (abs_exp_sub_exp_le ha (hba.trans ha))
    _ ≤ m * u ^ 2 / (1 - u) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg m)

/-- For every real `u < 1`, the power `(1 - u) ^ m` is at least `exp (-(m * (u / (1 - u))))`. With
`u = 1 / n` the exponent is `-m / (n - 1)`. -/
theorem exp_neg_mul_div_one_sub_le_one_sub_pow {u : ℝ} (hu : u < 1) (m : ℕ) :
    exp (-(m * (u / (1 - u)))) ≤ (1 - u) ^ m := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  rw [← mul_neg, exp_natCast_mul]
  gcongr
  rw [← le_log_iff_exp_le hpos]
  convert one_sub_inv_le_log_of_pos hpos using 1
  field

end Real
