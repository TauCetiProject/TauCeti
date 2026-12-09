/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PSeries.Alternating
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Power

/-!
# The integral of `-log x / (1 + x)` over the unit interval

We prove `∫₀¹ -log x / (1 + x) dx = π ^ 2 / 12`. For `0 < x < 1` the geometric series gives
`-log x / (1 + x) = ∑_{n ≥ 0} (-x) ^ n * -log x`, and at `x = 1` both sides vanish. The
monomial integral `∫₀¹ x ^ n * -log x dx = 1 / (n + 1) ^ 2`
(`TauCeti.integral_pow_mul_neg_log_pow`) shows that the integrals of the norms of the terms
form the summable series `∑ 1 / (n + 1) ^ 2`. So the integral and the sum commute
(`MeasureTheory.hasSum_integral_of_summable_integral_norm`), and the integral is the alternating
sum `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = π ^ 2 / 12`
(`TauCeti.hasSum_neg_one_pow_div_add_one_sq`). The interchange uses only the pointwise
geometric series on `(0, 1)`, not a uniform bound up to `x = 1`.

## Main statements

* `TauCeti.intervalIntegrable_neg_log_div_one_add`: `x ↦ -log x / (1 + x)` is interval
  integrable on `[0, 1]`.
* `TauCeti.hasSum_integral_neg_log_div_one_add`:
  `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = ∫₀¹ -log x / (1 + x) dx`.
* `TauCeti.integral_neg_log_div_one_add`: `∫₀¹ -log x / (1 + x) dx = π ^ 2 / 12`.

## References

* [Smyth2020] Lesson 9, digit statistics and problem 2.4. These are the interchange and
  evaluation items of section 4.7 of the `ProbabilisticAndMetricNumberTheory` roadmap.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- The function `x ↦ -log x / (1 + x)` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_neg_log_div_one_add :
    IntervalIntegrable (fun x : ℝ ↦ -log x / (1 + x)) volume 0 1 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by linarith [hx.1]
  simpa only [div_eq_mul_inv, Pi.neg_apply] using
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg.mul_continuousOn hcont

/-- On `(0, 1]`, the function `-log x / (1 + x)` is the sum of the series
`∑_{n ≥ 0} (-x) ^ n * -log x`: the geometric series for `x < 1`, and both sides vanish at
`x = 1`. -/
private theorem tsum_neg_pow_mul_neg_log {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∑' n : ℕ, (-x) ^ n * -log x = -log x / (1 + x) := by
  rw [tsum_mul_right]
  rcases hx.2.lt_or_eq with hx1 | rfl
  · rw [tsum_geometric_of_abs_lt_one (by rwa [abs_neg, abs_of_pos hx.1]), sub_neg_eq_add,
      div_eq_inv_mul]
  · simp

/-- **Interchange for the Gauss logarithmic integral.**
`∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = ∫₀¹ -log x / (1 + x) dx`. -/
theorem hasSum_integral_neg_log_div_one_add :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2)
      (∫ x in (0 : ℝ)..1, -log x / (1 + x)) := by
  have hint (n : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ n * (-log x) ^ 1) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_pow_mul_neg_log_pow n 1)
  have hval (n : ℕ) : ∫ x in Ioc (0 : ℝ) 1, x ^ n * (-log x) ^ 1 = 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow_mul_neg_log_pow]
    simp
  have hterm (n : ℕ) (x : ℝ) : (-x) ^ n * -log x = (-1) ^ n * (x ^ n * (-log x) ^ 1) := by
    rw [neg_pow, pow_one, mul_assoc]
  have hnorm (n : ℕ) : ∫ x in Ioc (0 : ℝ) 1, ‖(-x) ^ n * -log x‖ =
      ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2‖ := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ x ^ n * (-log x) ^ 1)
      fun x hx ↦ ?_, hval]
    · simp [norm_div]
    · dsimp only
      rw [norm_mul, norm_pow, norm_neg x, Real.norm_of_nonneg hx.1.le,
        Real.norm_of_nonneg (neg_nonneg.2 (log_nonpos hx.1.le hx.2)), pow_one]
  have h := hasSum_integral_of_summable_integral_norm
    (fun n ↦ by simpa only [hterm] using (hint n).const_mul ((-1 : ℝ) ^ n))
    (summable_norm_neg_one_pow_div_add_one_sq.congr fun n ↦ (hnorm n).symm)
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ (tsum_neg_pow_mul_neg_log hx).symm]
  convert h using 1
  funext n
  simp only [hterm, integral_const_mul, hval]
  ring

/-- **The Gauss logarithmic integral.** `∫₀¹ -log x / (1 + x) dx = π ^ 2 / 12`. -/
theorem integral_neg_log_div_one_add : ∫ x in (0 : ℝ)..1, -log x / (1 + x) = π ^ 2 / 12 :=
  hasSum_integral_neg_log_div_one_add.unique hasSum_neg_one_pow_div_add_one_sq

end TauCeti
