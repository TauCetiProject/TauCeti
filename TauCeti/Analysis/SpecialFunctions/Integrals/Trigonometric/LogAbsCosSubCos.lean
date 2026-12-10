/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# The integral of `log |cos φ - cos θ|` over a period

For every `φ`, `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`. Off the null set of angles with
`cos θ = cos φ`, the factorization `|cos θ - cos φ| = |e^{iθ} - e^{iφ}| |e^{iθ} - e^{-iφ}| / 2`
writes the integrand as a sum of logarithmic distances on the unit circle, whose circle averages
vanish by Mathlib's `circleAverage (log ‖· - a‖) 0 1 = log⁺ ‖a‖`.

## Main results

* `Real.log_abs_cos_sub_cos_eq`: the factorization of `log |cos φ - cos θ|`.
* `Real.intervalIntegrable_log_abs_cos_sub_cos`: `θ ↦ log |cos φ - cos θ|` is integrable on every
  interval.
* `Real.integral_log_abs_cos_sub_cos`: `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`.
-/

public section

open MeasureTheory Set

namespace Real

/-- Off the angles with the same cosine, `log |cos φ - cos θ|` is the sum of the logarithmic
distances from `e^{iθ}` to `e^{iφ}` and to `e^{-iφ}`, minus `log 2`. -/
theorem log_abs_cos_sub_cos_eq {φ θ : ℝ} (h : cos θ ≠ cos φ) :
    log |cos φ - cos θ| =
      log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
        log ‖circleMap 0 1 θ - (starRingEnd ℂ) (circleMap 0 1 φ)‖ - log 2 := by
  set p := ‖circleMap 0 1 θ - circleMap 0 1 φ‖
  set q := ‖circleMap 0 1 θ - (starRingEnd ℂ) (circleMap 0 1 φ)‖
  have hp : p ^ 2 = (cos θ - cos φ) ^ 2 + (sin θ - sin φ) ^ 2 := by
    simp only [p, Complex.sq_norm, Complex.normSq_apply, circleMap_zero, Complex.ofReal_one,
      one_mul, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hq : q ^ 2 = (cos θ - cos φ) ^ 2 + (sin θ + sin φ) ^ 2 := by
    simp only [q, Complex.sq_norm, Complex.normSq_apply, circleMap_zero, Complex.ofReal_one,
      one_mul, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hpq : p * q = 2 * |cos φ - cos θ| := by
    -- `sin² θ - sin² φ = cos² φ - cos² θ`, so `(sin θ - sin φ)² (sin θ + sin φ)²` equals
    -- `(cos φ - cos θ)² (cos φ + cos θ)²`. Expanding `p² q²` with this gives
    -- `(cos θ - cos φ)² (2 (sin² θ + cos² θ) + 2 (sin² φ + cos² φ)) = 4 (cos θ - cos φ)²`.
    have hs : ((sin θ - sin φ) * (sin θ + sin φ)) ^ 2 =
        ((cos φ - cos θ) * (cos φ + cos θ)) ^ 2 := by
      congr 1
      linear_combination sin_sq_add_cos_sq θ - sin_sq_add_cos_sq φ
    have hsq : (p * q) ^ 2 = (2 * |cos φ - cos θ|) ^ 2 := calc
      (p * q) ^ 2 = (cos θ - cos φ) ^ 2 *
          (2 * (sin θ ^ 2 + cos θ ^ 2) + 2 * (sin φ ^ 2 + cos φ ^ 2)) := by
        rw [mul_pow, hp, hq]
        linear_combination hs
      _ = (2 * |cos φ - cos θ|) ^ 2 := by
        rw [sin_sq_add_cos_sq, sin_sq_add_cos_sq, mul_pow, sq_abs]
        ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
  have hc : |cos φ - cos θ| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 h.symm)
  have hpq0 : p * q ≠ 0 := by rw [hpq]; positivity
  rw [← log_mul (left_ne_zero_of_mul hpq0) (right_ne_zero_of_mul hpq0), hpq,
    log_mul two_ne_zero hc]
  ring

/-- `θ ↦ log |cos φ - cos θ|` is integrable on every interval. It is `2π`-periodic, and over a
period `Real.log_abs_cos_sub_cos_eq` makes it agree almost everywhere with a sum of logarithmic
distances on the unit circle, minus `log 2`. -/
theorem intervalIntegrable_log_abs_cos_sub_cos (φ : ℝ) {a b : ℝ} :
    IntervalIntegrable (fun θ ↦ log |cos φ - cos θ|) volume a b := by
  refine Function.Periodic.intervalIntegrable₀ (fun θ ↦ by simp only [cos_add_two_pi])
    two_pi_pos.ne' ?_ a b
  have hia : CircleIntegrable (fun z ↦ log ‖z - circleMap 0 1 φ‖) 0 1 := by fun_prop
  have hib : CircleIntegrable (fun z ↦ log ‖z - (starRingEnd ℂ) (circleMap 0 1 φ)‖) 0 1 := by
    fun_prop
  have hI : IntervalIntegrable (fun θ ↦ log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
      log ‖circleMap 0 1 θ - (starRingEnd ℂ) (circleMap 0 1 φ)‖) volume 0 (2 * π) :=
    hia.add hib
  exact (hI.sub intervalIntegrable_const).congr_ae (ae_restrict_of_ae
    ((ae_cos_ne (cos φ)).mono fun θ hθ ↦ (log_abs_cos_sub_cos_eq hθ).symm))

/-- `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`: the logarithmic potential of the uniform angle
law, read through the cosine. -/
theorem integral_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in 0..2 * π, log |cos φ - cos θ| = -(2 * π) * log 2 := by
  set a : ℂ := circleMap 0 1 φ
  have ha : ‖a‖ = 1 := by simp [a]
  have hb : ‖(starRingEnd ℂ) a‖ = 1 := by rw [Complex.norm_conj, ha]
  have hia : CircleIntegrable (fun z ↦ log ‖z - a‖) 0 1 := by fun_prop
  have hib : CircleIntegrable (fun z ↦ log ‖z - (starRingEnd ℂ) a‖) 0 1 := by fun_prop
  have hcongr : ∫ θ in 0..2 * π, log |cos φ - cos θ| =
      ∫ θ in 0..2 * π, ((log ‖circleMap 0 1 θ - a‖ +
        log ‖circleMap 0 1 θ - (starRingEnd ℂ) a‖) - log 2) :=
    intervalIntegral.integral_congr_ae
      ((ae_cos_ne (cos φ)).mono fun θ hθ _ ↦ log_abs_cos_sub_cos_eq hθ)
  have hsum : circleAverage ((fun z ↦ log ‖z - a‖) +
      fun z ↦ log ‖z - (starRingEnd ℂ) a‖) 0 1 = 0 := by
    rw [circleAverage_add hia hib, circleAverage_log_norm_sub_const_eq_posLog,
      circleAverage_log_norm_sub_const_eq_posLog, ha, hb, posLog_one, add_zero]
  have hI : IntervalIntegrable (fun θ ↦ log ‖circleMap 0 1 θ - a‖ +
      log ‖circleMap 0 1 θ - (starRingEnd ℂ) a‖) volume 0 (2 * π) := hia.add hib
  have hint : ∫ θ in 0..2 * π, (log ‖circleMap 0 1 θ - a‖ +
      log ‖circleMap 0 1 θ - (starRingEnd ℂ) a‖) = 0 := by
    rw [circleAverage_def, smul_eq_mul, mul_eq_zero] at hsum
    simpa only [Pi.add_apply] using hsum.resolve_left (inv_ne_zero (by positivity))
  rw [hcongr, intervalIntegral.integral_sub hI intervalIntegrable_const,
    intervalIntegral.integral_const, hint, smul_eq_mul]
  ring

end Real
