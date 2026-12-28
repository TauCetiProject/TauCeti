/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.StationaryProcess.SpectralMeasure
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments

/-!
# Spectral moments of a stationary family

Let `X : ℝ → E` be a stationary family continuous at `0`, with autocovariance `C` and spectral
measure `μ`, so that `C(τ) = ∫ exp (2πiτξ) dμ(ξ)`. The moments of `μ` are read off from `C` at
lag `0`: if `μ` has a moment of order `n`, then `C` is of class `C^n` and its `n`-th derivative is
`∫ (2πiξ)^n exp (2πiτξ) dμ(ξ)`; conversely, if `C` is `C^(2k)` at `0`, then `μ` has a moment of
order `2k`.

The second moment is the one that governs the increments of the family, since
`‖X t - X s‖² = 2 (C(0) - Re C(t - s))`. It is finite exactly when `C` is `C²`, and exactly when
`‖X s - X t‖ = O(|s - t|)` as `s → t`; its value is given by `4π² ∫ ξ² dμ = -C''(0)`. In particular
a family with infinite second spectral moment is nowhere differentiable. No completeness of `E` is
needed here.

## Main results

* `TauCeti.IsInnerStationary.contDiff_autocov` and
  `TauCeti.IsInnerStationary.iteratedDeriv_autocov`: the derivatives of the autocovariance up to
  the order of a finite spectral moment.
* `TauCeti.IsInnerStationary.contDiffAt_autocov_zero_iff`: the autocovariance is `C^(2k)` at `0` if
  and only if the spectral measure has a moment of order `2k`.
* `TauCeti.IsInnerStationary.integrable_sq_spectralMeasure_iff_contDiff_autocov`: the second
  spectral moment is finite if and only if the autocovariance is `C²`.
* `TauCeti.IsInnerStationary.integral_sq_spectralMeasure`: `4π² ∫ ξ² dμ = -C''(0)`.
* `TauCeti.IsInnerStationary.integrable_sq_spectralMeasure_iff_isBigO_sub`: the second spectral
  moment is finite if and only if `X s - X t = O(s - t)` as `s → t`.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, §2.1, p. 28, and Theorem 2:12, pp. 46–47 (the second derivative of the covariance function
  at `0` and mean-square differentiability, for real processes).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real
open scoped Topology

namespace TauCeti.IsInnerStationary

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The squared increments of a stationary family are given by its autocovariance:
`‖X t - X s‖² = 2 (‖X 0‖² - Re C(t - s))`. -/
theorem norm_sub_sq_eq_autocov (hX : IsInnerStationary ℂ X) (s t : ℝ) :
    ‖X t - X s‖ ^ 2 = 2 * (‖X 0‖ ^ 2 - (autocov X (t - s)).re) := by
  rw [norm_sub_rev, @norm_sub_sq ℂ, hX.inner_eq_autocov, hX.norm_apply_eq s, hX.norm_apply_eq t,
    RCLike.re_eq_complex_re]
  ring

/-- If the spectral measure of a stationary family has a moment of order `n`, then the
autocovariance is of class `C^n`. -/
theorem contDiff_autocov (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) {n : ℕ}
    (h : MemLp id n (spectralMeasure X)) : ContDiff ℝ n (autocov X) := by
  rw [funext (hX.autocov_eq_charFun_spectralMeasure hc)]
  exact (contDiff_charFun h).comp (contDiff_const.mul contDiff_id)

/-- If the spectral measure `μ` of a stationary family has a moment of order `n`, then the `n`-th
derivative of the autocovariance at `τ` is `∫ (2πiξ)^n exp (2πiτξ) dμ(ξ)`. -/
theorem iteratedDeriv_autocov (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) {n : ℕ}
    (h : MemLp id n (spectralMeasure X)) (τ : ℝ) :
    iteratedDeriv n (autocov X) τ =
      ∫ ξ, (2 * π * ξ * I) ^ n * cexp (2 * π * ξ * τ * I) ∂(spectralMeasure X) := by
  rw [funext (hX.autocov_eq_charFun_spectralMeasure hc),
    iteratedDeriv_comp_const_smul (contDiff_charFun h)]
  simp only [iteratedDeriv_charFun h, Complex.real_smul]
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  push_cast
  ring_nf

/-- The autocovariance of a stationary family is `C^(2k)` at `0` if and only if the spectral measure
has a moment of order `2k`. -/
theorem contDiffAt_autocov_zero_iff (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (k : ℕ) :
    ContDiffAt ℝ (2 * k : ℕ) (autocov X) 0 ↔ MemLp id (2 * k : ℕ) (spectralMeasure X) := by
  refine ⟨fun h ↦ ContDiffAt.memLp_id_of_charFun ?_, fun h ↦ (hX.contDiff_autocov hc h).contDiffAt⟩
  have hcomp : charFun (spectralMeasure X) = autocov X ∘ fun t ↦ (2 * π)⁻¹ * t := by
    funext t
    rw [Function.comp_apply, ← hX.charFun_spectralMeasure hc,
      mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  rw [hcomp]
  exact ContDiffAt.comp 0 (by simpa using h) (contDiff_const.mul contDiff_id).contDiffAt

/-- The second spectral moment of a stationary family is finite if and only if the autocovariance
is of class `C²`. -/
theorem integrable_sq_spectralMeasure_iff_contDiff_autocov (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) ↔ ContDiff ℝ 2 (autocov X) := by
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).symm.trans ?_
  exact ⟨fun h ↦ hX.contDiff_autocov hc (n := 2) h,
    fun h ↦ (hX.contDiffAt_autocov_zero_iff hc 1).1 h.contDiffAt⟩

/-- **The second spectral moment.** If the spectral measure `μ` of a stationary family has a finite
second moment, then `4π² ∫ ξ² dμ = -C''(0)`, where `C` is the autocovariance. -/
theorem integral_sq_spectralMeasure (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (h : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X)) :
    ((4 * π ^ 2 * ∫ ξ, ξ ^ 2 ∂(spectralMeasure X) : ℝ) : ℂ) = -iteratedDeriv 2 (autocov X) 0 := by
  have h2 : MemLp id 2 (spectralMeasure X) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h
  rw [hX.iteratedDeriv_autocov hc (n := 2) h2, ← integral_neg, ← integral_const_mul,
    ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow, I_sq]
  push_cast
  ring

/-- For any time `t`, the second spectral moment of a stationary family is finite if and only if
`X s - X t = O(s - t)` as `s → t`. In particular it is finite if the family is differentiable
at `t`. -/
theorem integrable_sq_spectralMeasure_iff_isBigO_sub (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (t : ℝ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) ↔
      (fun s ↦ X s - X t) =O[𝓝 t] fun s ↦ s - t := by
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).symm.trans ?_
  rw [memLp_two_iff_isBigO_sub_re_charFun]
  -- The increment and the characteristic function are related by the substitution `u = 2π(s - t)`.
  have hsq (s : ℝ) : ‖X s - X t‖ ^ 2 = 2 * ((spectralMeasure X).real Set.univ -
      (charFun (spectralMeasure X) (2 * π * (s - t))).re) := by
    rw [hX.norm_sub_sq_eq_autocov, hX.charFun_spectralMeasure hc, hX.spectralMeasure_real_univ hc]
  have hto : Tendsto (fun s ↦ 2 * π * (s - t)) (𝓝 t) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hfrom : Tendsto (fun u ↦ (2 * π)⁻¹ * u + t) (𝓝 0) (𝓝 t) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  constructor <;> intro h
  · refine IsBigO.of_norm_left (IsBigO.of_pow two_ne_zero ?_)
    simp only [Pi.pow_def, hsq]
    refine ((h.comp_tendsto hto).const_mul_left 2).trans ?_
    simp only [Function.comp_def, mul_pow]
    exact (isBigO_refl _ _).const_mul_left _
  · have h2 := (h.norm_left.pow 2).comp_tendsto hfrom
    simp only [Function.comp_def, hsq, add_sub_cancel_right,
      mul_inv_cancel_left₀ Real.two_pi_pos.ne', mul_pow] at h2
    exact ((isBigO_const_mul_left_iff two_ne_zero).1 h2).trans
      ((isBigO_refl _ _).const_mul_left _)

end TauCeti.IsInnerStationary
