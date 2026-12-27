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

Two further bounds are relative to `exp (-(m * u))`, so they stay useful when `m * u` is large:
`(1 - m * u ^ 2) * exp (-(m * u)) ≤ (1 - u) ^ m` for every real `u ≤ 1`
(`Real.one_sub_mul_sq_mul_exp_neg_le_one_sub_pow`), and lowering the exponent by `k` costs at most
a factor `exp (k * u)`: `(1 - u) ^ (m - k) ≤ exp (k * u) * exp (-(m * u))` for `0 ≤ u ≤ 1`
(`Real.one_sub_pow_sub_le_exp_mul_exp_neg`).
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

/-- A lower bound for `(1 - u) ^ m` relative to `exp (-(m * u))`: the relative error is at most
`m * u ^ 2`. -/
theorem one_sub_mul_sq_mul_exp_neg_le_one_sub_pow {u : ℝ} (hu : u ≤ 1) (m : ℕ) :
    (1 - m * u ^ 2) * exp (-(m * u)) ≤ (1 - u) ^ m := by
  rcases le_or_gt 1 (m * u ^ 2) with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_nonneg _)).trans
      (pow_nonneg (by linarith) m)
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hsq : u ^ 2 ≤ 1 :=
    (le_mul_of_one_le_left (sq_nonneg u) (Nat.one_le_cast.2 hm)).trans h.le
  have hbase : (1 - u ^ 2) * exp (-u) ≤ 1 - u := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos u)]
    nlinarith [add_one_le_exp u]
  calc
    (1 - m * u ^ 2) * exp (-(m * u)) ≤ (1 - u ^ 2) ^ m * exp (-(m * u)) := by
      gcongr
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -u ^ 2) (by linarith) m
    _ = ((1 - u ^ 2) * exp (-u)) ^ m := by rw [mul_pow, ← exp_natCast_mul, mul_neg]
    _ ≤ (1 - u) ^ m :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (exp_nonneg _)) hbase m

/-- An upper bound for a power of `1 - u` whose exponent is lowered by `k`, with truncated
subtraction, relative to `exp (-(m * u))`. -/
theorem one_sub_pow_sub_le_exp_mul_exp_neg {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (m k : ℕ) :
    (1 - u) ^ (m - k) ≤ exp (k * u) * exp (-(m * u)) := by
  have hmk : (m : ℝ) ≤ (m - k : ℕ) + k := by exact_mod_cast le_tsub_add
  calc
    (1 - u) ^ (m - k) ≤ exp (-u) ^ (m - k) :=
      pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg u) _
    _ = exp (-((m - k : ℕ) * u)) := by rw [← exp_natCast_mul, mul_neg]
    _ ≤ exp (k * u) * exp (-(m * u)) := by
      rw [← exp_add, exp_le_exp]
      nlinarith

end Real
