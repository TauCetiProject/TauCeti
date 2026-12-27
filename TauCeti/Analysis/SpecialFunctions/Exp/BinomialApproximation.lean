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
Consequently `(1 - pᵢ) ^ mᵢ` is asymptotic to `exp (-(mᵢ pᵢ))` along any filter with `mᵢ pᵢ² → 0`
(`Real.tendsto_one_sub_pow_mul_exp`).
-/

public section

open Filter
open scoped Topology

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

/-- If `mᵢ pᵢ² → 0` along a filter, then `(1 - pᵢ) ^ mᵢ` is asymptotic to `exp (-(mᵢ pᵢ))`: the
product `(1 - pᵢ) ^ mᵢ * exp (mᵢ pᵢ)` tends to `1`. The product `mᵢ pᵢ` need not converge. -/
theorem tendsto_one_sub_pow_mul_exp {ι : Type*} {l : Filter ι} {m : ι → ℕ} {p : ι → ℝ}
    (h : Tendsto (fun i ↦ m i * p i ^ 2) l (𝓝 0)) :
    Tendsto (fun i ↦ (1 - p i) ^ m i * exp (m i * p i)) l (𝓝 1) := by
  have hlow : Tendsto (fun i ↦ exp (-(2 * (m i * p i ^ 2)))) l (𝓝 1) := by
    simpa using ((h.const_mul 2).neg).rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with i hi
    rcases Nat.eq_zero_or_pos (m i) with hm | hm
    · simp [hm]
    have hm' : (1 : ℝ) ≤ m i := by exact_mod_cast hm
    have hp : p i < 1 / 2 := by nlinarith [sq_nonneg (p i)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (exp_neg_mul_div_one_sub_le_one_sub_pow (hp.trans (by norm_num)) (m i)) (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    have key : p i / (1 - p i) - p i ≤ 2 * p i ^ 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (p i)) (sub_nonneg.2 hp.le)]
    linarith [mul_le_mul_of_nonneg_left key (Nat.cast_nonneg (α := ℝ) (m i))]
  · calc (1 - p i) ^ m i * exp (m i * p i)
        ≤ exp (-p i) ^ m i * exp (m i * p i) := by
          gcongr
          · linarith
          · exact one_sub_le_exp_neg (p i)
      _ = 1 := by rw [← exp_natCast_mul, ← exp_add]; simp

end Real
