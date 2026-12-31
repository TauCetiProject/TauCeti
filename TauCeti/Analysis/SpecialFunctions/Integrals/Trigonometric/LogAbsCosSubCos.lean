/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.LogSinMulCos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# The cosine moments of `log |cos φ - cos θ|` over a period

For every `φ`, `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`. Off the null set of angles with
`cos θ = cos φ`, the factorization `Real.log_abs_cos_sub_cos_eq` writes the integrand as a sum of
logarithmic distances on the unit circle, minus `log 2`, and the circle averages of these
distances vanish by Mathlib's `circleAverage (log ‖· - a‖) 0 1 = log⁺ ‖a‖`.

For `k ≠ 0` the integral against `cos (k θ)` is `-(2π / k) cos (k φ)`. It follows from the
factorization of `cos φ - cos θ` into two sines and the Fourier coefficients of `log (sin x)`.

## Main results

* `Real.integral_log_abs_cos_sub_cos`: `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`.
* `Real.integral_log_abs_cos_sub_cos_mul_cos`:
  `∫₀^{2π} log |cos φ - cos θ| cos (k θ) dθ = -(2π / k) cos (k φ)` for `k ≠ 0`.
-/

public section

open MeasureTheory ComplexConjugate

namespace Real

/-- `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`: the logarithmic potential of the uniform angle
law, read through the cosine. -/
theorem integral_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in 0..2 * π, log |cos φ - cos θ| = -(2 * π) * log 2 := by
  set a : ℂ := circleMap 0 1 φ
  have hia : CircleIntegrable (fun z ↦ log ‖z - a‖) 0 1 := by fun_prop
  have hib : CircleIntegrable (fun z ↦ log ‖z - conj a‖) 0 1 := by fun_prop
  have hI : IntervalIntegrable (fun θ ↦ log ‖circleMap 0 1 θ - a‖ +
      log ‖circleMap 0 1 θ - conj a‖) volume 0 (2 * π) :=
    (circleIntegrable_def _ 0 1).1 (hia.add hib)
  have hsum : circleAverage ((fun z ↦ log ‖z - a‖) + fun z ↦ log ‖z - conj a‖) 0 1 = 0 := by
    simp [circleAverage_add hia hib, circleAverage_log_norm_sub_const_eq_posLog, a]
  have hint : ∫ θ in 0..2 * π, (log ‖circleMap 0 1 θ - a‖ + log ‖circleMap 0 1 θ - conj a‖) =
      0 := by
    rw [circleAverage_def, smul_eq_mul, mul_eq_zero] at hsum
    simpa only [Pi.add_apply] using hsum.resolve_left (inv_ne_zero (by positivity))
  rw [intervalIntegral.integral_congr_ae
      ((ae_cos_ne (cos φ)).mono fun θ hθ _ ↦ log_abs_cos_sub_cos_eq hθ),
    intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    hint, smul_eq_mul]
  ring

/-- The Fourier integral of the translate `θ ↦ log (sin (θ / 2 + a / 2))`, over a full period. -/
private lemma integral_log_sin_half_mul_cos_mul {k : ℕ} (hk : k ≠ 0) (a : ℝ) :
    ∫ θ in 0..2 * π, log (sin (θ / 2 + a / 2)) * cos (k * θ) = -π / k * cos (k * a) := by
  set g : ℝ → ℝ := fun x ↦ log (sin x) * cos (2 * k * x - k * a)
  have hg : g.Periodic π := fun x ↦ by
    simp only [g]
    rw [sin_add_pi, log_neg_eq_log,
      show 2 * k * (x + π) - k * a = 2 * k * x - k * a + k * (2 * π) by ring,
      cos_add_nat_mul_two_pi]
  have hlog : IntervalIntegrable (fun x ↦ log (sin x)) volume 0 π := intervalIntegrable_log_sin
  calc ∫ θ in 0..2 * π, log (sin (θ / 2 + a / 2)) * cos (k * θ)
      = ∫ θ in 0..2 * π, g (θ / 2 + a / 2) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [g]
        congr 2
        ring
    _ = 2 * ∫ x in a / 2..a / 2 + π, g x := by
        rw [intervalIntegral.integral_comp_div_add _ two_ne_zero, smul_eq_mul]
        congr 2 <;> ring
    _ = 2 * ∫ x in 0..π, (cos (k * a) * (log (sin x) * cos (2 * k * x)) +
          sin (k * a) * (log (sin x) * sin (2 * k * x))) := by
        rw [hg.intervalIntegral_add_eq (a / 2) 0, zero_add]
        congr 1
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [g, cos_sub]
        ring
    _ = -π / k * cos (k * a) := by
        rw [intervalIntegral.integral_add
            ((hlog.mul_continuousOn (by fun_prop)).const_mul _)
            ((hlog.mul_continuousOn (by fun_prop)).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_log_sin_mul_cos_two_mul hk, integral_log_sin_mul_sin_two_mul]
        field_simp
        ring

/-- For `k ≠ 0`, `∫₀^{2π} log |cos φ - cos θ| cos (k θ) dθ = -(2π / k) cos (k φ)`. For `k = 0` the
integral is `-2π log 2`, by `Real.integral_log_abs_cos_sub_cos`. -/
theorem integral_log_abs_cos_sub_cos_mul_cos {k : ℕ} (hk : k ≠ 0) (φ : ℝ) :
    ∫ θ in 0..2 * π, log |cos φ - cos θ| * cos (k * θ) = -(2 * π / k) * cos (k * φ) := by
  have hint (a : ℝ) : IntervalIntegrable (fun θ ↦ log (sin (θ / 2 + a / 2)) * cos (k * θ))
      volume 0 (2 * π) := by
    have h := ((intervalIntegrable_log_sin (a := a / 2) (b := π + a / 2)).comp_add_right
      (a / 2)).comp_mul_left (c := 2⁻¹)
    refine IntervalIntegrable.mul_continuousOn ?_ (by fun_prop)
    simpa [Function.comp_def, div_eq_inv_mul, mul_comm π] using h
  have hae : ∀ᵐ θ : ℝ, θ ∈ Set.uIoc 0 (2 * π) → log |cos φ - cos θ| * cos (k * θ) =
      log 2 * cos (k * θ) + (log (sin (θ / 2 + φ / 2)) * cos (k * θ) +
        log (sin (θ / 2 + -φ / 2)) * cos (k * θ)) := by
    filter_upwards [ae_cos_ne (cos φ)] with θ hθ _
    have hfac : cos φ - cos θ = 2 * (sin (θ / 2 + φ / 2) * sin (θ / 2 + -φ / 2)) := by
      rw [cos_sub_cos, show (φ - θ) / 2 = -(θ / 2 + -φ / 2) by ring, sin_neg,
        show (φ + θ) / 2 = θ / 2 + φ / 2 by ring]
      ring
    have h0 := sub_ne_zero.2 hθ.symm
    rw [hfac] at h0 ⊢
    rw [log_abs, log_mul two_ne_zero (right_ne_zero_of_mul h0),
      log_mul (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
        (right_ne_zero_of_mul (right_ne_zero_of_mul h0))]
    ring
  have hcos : ∫ θ in 0..2 * π, cos (k * θ) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left _ (Nat.cast_ne_zero.2 hk), integral_cos]
    have h : sin (k * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 k
    simp [h]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hint φ).add (hint (-φ))),
    intervalIntegral.integral_add (hint φ) (hint (-φ)), intervalIntegral.integral_const_mul, hcos,
    integral_log_sin_half_mul_cos_mul hk, integral_log_sin_half_mul_cos_mul hk, mul_neg, cos_neg]
  ring

end Real
