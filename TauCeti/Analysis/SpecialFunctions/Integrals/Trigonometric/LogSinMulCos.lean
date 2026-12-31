/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# The Fourier coefficients of `log (sin x)`

For every `k ≠ 0`, `∫₀^π log (sin x) cos (2 k x) dx = -π / (2 k)`, and
`∫₀^π log (sin x) sin (2 k x) dx = 0`. Together with Mathlib's `integral_log_sin_zero_pi`, the case
`k = 0` of the first integral, these are the Fourier coefficients of the `π`-periodic function
`log |sin x|`.

## Main results

* `Real.integral_log_sin_mul_cos_two_mul`: `∫₀^π log (sin x) cos (2 k x) dx = -π / (2 k)`.
* `Real.integral_log_sin_mul_sin_two_mul`: `∫₀^π log (sin x) sin (2 k x) dx = 0`.
-/

public section

open MeasureTheory Polynomial.Chebyshev

namespace Real

/-- For `k ≠ 0`, `∫₀^π log (sin x) cos (2 k x) dx = -π / (2 k)`. For `k = 0` the integral is
`-π log 2`, by `integral_log_sin_zero_pi`. -/
theorem integral_log_sin_mul_cos_two_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ x in 0..π, log (sin x) * cos (2 * k * x) = -π / (2 * k) := by
  have hk0 : (2 * k : ℝ) ≠ 0 := by positivity
  -- `sin (2 k x) = u (cos x) sin x` for the polynomial `u` below, so the boundary terms vanish.
  set u := U ℝ (2 * k - 1)
  have hu (x : ℝ) : u.eval (cos x) * sin x = sin (2 * k * x) := by
    have h := U_real_cos (θ := x) (n := 2 * k - 1)
    push_cast at h
    rwa [sub_add_cancel] at h
  have hlog : IntervalIntegrable (fun x ↦ log (sin x)) volume 0 π := intervalIntegrable_log_sin
  have hint : IntervalIntegrable (fun x ↦ log (sin x) * cos (2 * k * x)) volume 0 π :=
    hlog.mul_continuousOn (by fun_prop)
  have hu' : Continuous fun x ↦ u.eval (cos x) := by fun_prop
  have hcont : Continuous fun x ↦ u.eval (cos x) * cos x := hu'.mul continuous_cos
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioo 0 π) :
      HasDerivAt (fun x ↦ u.eval (cos x) * (sin x * log (sin x)))
        (2 * k * (log (sin x) * cos (2 * k * x)) + u.eval (cos x) * cos x) x := by
    have hs : sin x ≠ 0 := (sin_pos_of_mem_Ioo hx).ne'
    have h := (hasDerivAt_const_mul (x := x) (2 * k : ℝ)).sin.fun_mul ((hasDerivAt_sin x).log hs)
    simp only [← mul_assoc, hu]
    refine h.congr_deriv ?_
    rw [← hu]
    field_simp
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x ↦ u.eval (cos x) * (sin x * log (sin x))) pi_nonneg
    (hu'.mul (continuous_mul_log.comp continuous_sin)).continuousOn hderiv
    ((hint.const_mul _).add (hcont.intervalIntegrable _ _))
  have hπ : ∫ x in 0..π, u.eval (cos x) * cos x = π := by
    have hpoly : u * Polynomial.X = U ℝ ((2 * k : ℕ) : ℤ) - T ℝ ((2 * k : ℕ) : ℤ) := by
      have h := U_eq_X_mul_U_add_T ℝ (2 * k - 1)
      rw [sub_add_cancel] at h
      push_cast
      rw [h]
      ring
    rw [← integral_measureT_eq_integral_cos (f := fun x ↦ u.eval x * x)]
    simp only [← Polynomial.eval_mul_X, hpoly, Polynomial.eval_sub]
    rw [integral_sub (integrable_measureT (by fun_prop)) (integrable_measureT (by fun_prop)),
      integral_eval_U_real_measureT_of_even (even_two_mul k),
      integral_eval_T_real_measureT_of_ne_zero (by exact_mod_cast hk0), sub_zero]
  rw [intervalIntegral.integral_add (hint.const_mul _) (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hπ] at hF
  simp only [sin_pi, sin_zero, zero_mul, mul_zero, sub_self] at hF
  rw [eq_div_iff hk0]
  linear_combination hF

/-- `∫₀^π log (sin x) sin (2 k x) dx = 0`, since the integrand is odd about `π / 2`. -/
theorem integral_log_sin_mul_sin_two_mul (k : ℕ) :
    ∫ x in 0..π, log (sin x) * sin (2 * k * x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
    (fun x ↦ log (sin x) * sin (2 * k * x)) π
  have hsin (x : ℝ) : sin (2 * k * (π - x)) = -sin (2 * k * x) := by
    rw [show 2 * k * (π - x) = k * (2 * π) - 2 * k * x by ring, sin_nat_mul_two_pi_sub]
  simp only [sin_pi_sub, hsin, mul_neg, intervalIntegral.integral_neg, sub_self, sub_zero] at h
  linarith

end Real
