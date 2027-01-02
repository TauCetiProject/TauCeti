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
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Fourier coefficients of `log (sin x)`

For every `k ≠ 0`, `∫₀^π log (sin x) cos (2 k x) dx = -π / (2 k)`, and
`∫₀^π log (sin x) sin (2 k x) dx = 0`. Together with Mathlib's `integral_log_sin_zero_pi`, the case
`k = 0` of the first integral, these are the Fourier coefficients of the `π`-periodic function
`log |sin x|`. In the variable `θ = 2 x`, the cosine coefficient of any translate of this function
follows by convolution with the cosine.

## Main results

* `TauCeti.integral_log_sin_mul_cos_two_mul`: `∫₀^π log (sin x) cos (2 k x) dx = -π / (2 k)`
  for `k ≠ 0`.
* `TauCeti.integral_log_sin_mul_sin_two_mul`: `∫₀^π log (sin x) sin (2 k x) dx = 0`.
* `TauCeti.integral_log_sin_add_div_two_mul_cos_mul`:
  `∫₀^{2π} log (sin ((θ + a) / 2)) cos (k θ) dθ = -(π / k) cos (k a)` for `k ≠ 0`.
-/

public section

open MeasureTheory Polynomial.Chebyshev Real

namespace TauCeti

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

/-- For `k ≠ 0` and every real `a`,
`∫₀^{2π} log (sin ((θ + a) / 2)) cos (k θ) dθ = -(π / k) cos (k a)`. Here `log` is Mathlib's real
logarithm, so that `log (sin x) = log |sin x|`. -/
theorem integral_log_sin_add_div_two_mul_cos_mul {k : ℕ} (hk : k ≠ 0) (a : ℝ) :
    ∫ θ in 0..2 * π, log (sin ((θ + a) / 2)) * cos (k * θ) = -(π / k) * cos (k * a) := by
  set g : ℝ → ℝ := fun u ↦ log (sin (u / 2))
  have hper : g.Periodic (2 * π) := fun u ↦ by
    simp only [g, add_div, mul_div_cancel_left₀ π two_ne_zero, sin_add_pi, log_neg_eq_log]
  have heven (u : ℝ) : g (-u) = g u := by
    simp only [g, neg_div, sin_neg, log_neg_eq_log]
  have hg : IntervalIntegrable g volume (-π) π := by
    simpa [g, div_eq_inv_mul] using
      (intervalIntegrable_log_sin (a := -π / 2) (b := π / 2)).comp_mul_left (c := 2⁻¹)
  have hperiod {f : ℝ → ℝ} (hf : f.Periodic (2 * π)) :
      ∫ θ in -π..π, cos (k * θ) * f θ = ∫ θ in 0..2 * π, cos (k * θ) * f θ := by
    have h : (fun θ ↦ cos (k * θ) * f θ).Periodic (2 * π) := fun θ ↦ by
      simp only [mul_add, cos_add_nat_mul_two_pi, hf θ]
    simpa [neg_div] using h.intervalIntegral_neg_div_two_eq
  -- The unshifted coefficient, by the substitution `u = 2 x`.
  have hcoeff : ∫ u in 0..2 * π, cos (k * u) * g u = -(π / k) := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := π)
      (fun u ↦ cos (k * u) * g u) (two_ne_zero' ℝ)
    have hcongr (x : ℝ) : cos (k * (2 * x)) * g (2 * x) = log (sin x) * cos (2 * k * x) := by
      simp only [g, mul_div_cancel_left₀ x two_ne_zero]
      ring_nf
    simp only [hcongr, integral_log_sin_mul_cos_two_mul hk, mul_zero, smul_eq_mul] at h
    field_simp at h ⊢
    linarith
  have hconv := hper.integral_cos_int_mul_smul_comp_sub_neg_pi_pi_of_even (.of_forall heven) hg
    k (-a)
  simp only [Int.cast_natCast, smul_eq_mul, mul_neg, cos_neg] at hconv
  rw [hperiod hper, hperiod (hper.const_sub (-a)), hcoeff] at hconv
  have hshift (θ : ℝ) : log (sin ((θ + a) / 2)) * cos (k * θ) = cos (k * θ) * g (-a - θ) := by
    rw [show -a - θ = -(θ + a) by ring, heven, mul_comm]
  simp only [hshift]
  rw [hconv, mul_comm]

end TauCeti
