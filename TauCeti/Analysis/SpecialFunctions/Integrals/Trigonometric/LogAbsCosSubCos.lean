/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# The integral of `log |cos φ - cos θ|` over a period

Factor the distance from a Joukowski image to a cosine into two circle distances.
Their logarithmic averages are given by `circleAverage_log_norm_sub_const_eq_posLog`.
On the unit circle both averages vanish. The Joukowski factorization follows
Borodachov–Hardin–Saff, *Discrete Energy on Rectifiable Sets*, proof of Proposition 4.6.1,
pp. 176–177.

## Main results

* `Real.integral_log_norm_joukowski_sub_cos`: the period integral for a complex Joukowski image.
* `Real.integral_log_abs_cos_sub_cos`: `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`.
-/

public section

open MeasureTheory

namespace Real

/-- The period integral of the logarithmic distance from the Joukowski image of `ξ` to
the cosine, in terms of the positive logarithms of the two reciprocal radii. -/
theorem integral_log_norm_joukowski_sub_cos (ξ : ℂ) :
    ∫ θ in 0..2 * π, log ‖(ξ + ξ⁻¹) / 2 - (cos θ : ℂ)‖ =
      2 * π * (log⁺ ‖ξ‖ + log⁺ ‖ξ⁻¹‖ - log 2) := by
  -- At zero the totalized Joukowski expression has the same value as at i.
  wlog hξ : ξ ≠ 0 generalizing ξ
  · push Not at hξ
    subst ξ
    simpa [Complex.inv_I] using this Complex.I Complex.I_ne_zero
  set z := (ξ + ξ⁻¹) / 2 with hz
  have hint (a : ℂ) :
      IntervalIntegrable (fun θ => log ‖circleMap 0 1 θ - a‖) volume 0 (2 * π) :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun w => w - a) (by fun_prop)
  have havg (a : ℂ) : (2 * π)⁻¹ * ∫ θ in 0..2 * π, log ‖circleMap 0 1 θ - a‖ = log⁺ ‖a‖ := by
    rw [← circleAverage_log_norm_sub_const_eq_posLog, circleAverage_def, smul_eq_mul]
  have hcongr : ∫ θ in 0..2 * π, log ‖z - (cos θ : ℂ)‖ = ∫ θ in 0..2 * π,
      (log ‖circleMap 0 1 θ - ξ‖ + log ‖circleMap 0 1 θ - ξ⁻¹‖ - log 2) := by
    refine intervalIntegral.integral_congr_ae ((ae_cos_ne z.re).mono fun θ hθ _ => ?_)
    have hne : ‖z - (cos θ : ℂ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact fun h => hθ (by rw [h, Complex.ofReal_re])
    have h := Complex.norm_joukowski_sub_cos hξ θ
    rw [← hz] at h
    rw [h] at hne ⊢
    have hne' := (div_ne_zero_iff.1 hne).1
    rw [log_div hne' two_ne_zero, log_mul (left_ne_zero_of_mul hne')
      (right_ne_zero_of_mul hne')]
  rw [hcongr, intervalIntegral.integral_sub ((hint ξ).add (hint ξ⁻¹)) intervalIntegrable_const,
    intervalIntegral.integral_add (hint ξ) (hint ξ⁻¹), intervalIntegral.integral_const]
  rw [← havg, ← havg, smul_eq_mul]
  field_simp
  ring

/-- `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`: the logarithmic potential of the uniform angle
law, read through the cosine. -/
theorem integral_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in 0..2 * π, log |cos φ - cos θ| = -(2 * π) * log 2 := by
  have h := integral_log_norm_joukowski_sub_cos (circleMap 0 1 φ)
  simp only [Complex.joukowski_circleMap, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  simpa using h

end Real
