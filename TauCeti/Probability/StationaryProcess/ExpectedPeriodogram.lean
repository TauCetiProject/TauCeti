/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StationaryProcess.Atoms
public import TauCeti.Probability.StationaryProcess.SecondOrder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# The expected periodogram of a stationary process

The periodogram of a family `X` of vectors in `L²(P)` is the squared norm of a Bochner integral in
`L²(P)`. The periodogram of a random process is instead computed on each sample function `t ↦ Y t ω`
by an ordinary time integral, and its expectation is taken afterwards. This file proves that, for a
jointly measurable process, the two agree
(`TauCeti.periodogram_eq_integral_periodogram`), and states the Wiener–Khinchin theorem and the
mean-square law of large numbers for second-order stationary processes in terms of their sample
functions.

Let `Z : ℝ → Ω → ℝ` be a jointly measurable, mean-square continuous, second-order stationary
process over a finite measure `P`, with covariance `C(τ) = cov(Z τ, Z 0)` and spectral measure `μ`,
that of the centred process `TauCeti.IsSecondOrderField.centeredLp`.

## Main results

* `TauCeti.IsSecondOrderStationary.tendsto_integral_mul_integral_periodogram`: the expected
  periodograms of the centred sample functions converge weakly to `μ` as the observation time grows.
* `TauCeti.IsSecondOrderStationary.tendsto_integral_periodogram`: if `C` is integrable, they
  converge at every frequency to `𝓕 C`.
* `TauCeti.IsSecondOrderStationary.tendsto_integral_sq_average_sub`: the mean square error
  `E (T⁻¹ ∫₀ᵀ Z t dt - m)²` of the time average as an estimator of the mean `m` tends to `μ {0}`.
* `TauCeti.IsSecondOrderStationary.tendsto_integral_sq_average_sub_zero_iff`: it tends to `0`
  exactly when the averages of `C` over `[0, T]` do.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorem 4:3, pp. 83–86 (the expected periodogram, in angular frequency), and
  Theorem 2:18(a), p. 54 (the law of large numbers).
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Topology
open scoped BoundedContinuousFunction FourierTransform

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SFinite P] {X : ℝ → Lp E 2 P} {Y : ℝ → Ω → E} {T : ℝ}

/-- **The periodogram in `L²` is the expected periodogram.** Let `X t`, for `t` between `0` and `T`,
be an integrable family in `L²(P; E)` represented by a jointly measurable process `Y`. The
periodogram of `X` is the expectation of the periodogram of the sample functions `t ↦ Y t ω`. -/
theorem periodogram_eq_integral_periodogram (hX : IntervalIntegrable X volume 0 T)
    (hY : AEStronglyMeasurable (Function.uncurry Y)
      ((volume.restrict (Set.uIoc 0 T)).prod P))
    (heq : ∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), X t =ᵐ[P] Y t) (ξ : ℝ) :
    periodogram X T ξ = ∫ ω, periodogram (fun t ↦ Y t ω) T ξ ∂P := by
  have he : Continuous fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I)) := by fun_prop
  have hi : Integrable (fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I)) • X t)
      (volume.restrict (Set.uIoc 0 T)) :=
    intervalIntegrable_iff.1 (hX.continuousOn_smul he.continuousOn)
  have hrep := hi.coeFn_integral_Lp (X := fun (t : ℝ) ω ↦ cexp (-(2 * π * ξ * t * I)) • Y t ω)
    (he.aestronglyMeasurable.comp_fst.smul hY) <| by
      filter_upwards [heq] with t ht
      filter_upwards [Lp.coeFn_smul (cexp (-(2 * π * ξ * t * I))) (X t), ht] with ω h₁ h₂
      rw [h₁, Pi.smul_apply, h₂]
  simp only [periodogram_def, integral_div, intervalIntegral.norm_intervalIntegral_eq]
  -- The two real scalar actions on `Lp E 2 P`, by restriction from `ℂ` and by the pointwise real
  -- action, agree by instance unfolding.
  exact congrArg (· / T) (Lp.norm_sq_eq_integral_of_ae_eq hrep)

end Family

namespace IsSecondOrderStationary

variable [IsFiniteMeasure P] {Z : ℝ → Ω → ℝ}

/-- The centred process is jointly measurable, the mean being constant in time. -/
private theorem aestronglyMeasurable_centered (hZ : IsSecondOrderStationary Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) (s : Set ℝ) :
    AEStronglyMeasurable (Function.uncurry fun t ω ↦ ((Z t ω - P[Z t] : ℝ) : ℂ))
      ((volume.restrict s).prod P) := by
  simp only [hZ.integral_eq _ 0]
  exact continuous_ofReal.comp_aestronglyMeasurable <|
    (hm.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).sub
      aestronglyMeasurable_const

/-- The periodogram of the centred process in `L²(P; ℂ)` is the expected periodogram of the centred
sample functions `t ↦ Z t ω - E Z t`. -/
theorem periodogram_centeredLp (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) (T ξ : ℝ) :
    periodogram hZ.isSecondOrderField.centeredLp T ξ =
      ∫ ω, periodogram (fun t ↦ ((Z t ω - P[Z t] : ℝ) : ℂ)) T ξ ∂P :=
  periodogram_eq_integral_periodogram ((hZ.continuous_centeredLp hc).intervalIntegrable _ _)
    (hZ.aestronglyMeasurable_centered hm _)
    (ae_of_all _ fun t ↦ hZ.isSecondOrderField.coeFn_centeredLp t) ξ

/-- **The Wiener–Khinchin theorem for processes, weak form.** The expected periodograms of the
centred sample functions converge weakly to the spectral measure as the observation time grows. -/
theorem tendsto_integral_mul_integral_periodogram (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun T ↦ ∫ ξ, g ξ * ∫ ω, periodogram (fun t ↦ ((Z t ω - P[Z t] : ℝ) : ℂ)) T ξ ∂P)
      atTop (𝓝 (∫ ξ, g ξ ∂spectralMeasure hZ.isSecondOrderField.centeredLp)) := by
  simpa only [hZ.periodogram_centeredLp hc hm] using
    hZ.isInnerStationary_centeredLp.tendsto_integral_mul_periodogram
      (hZ.continuousAt_centeredLp_zero_iff.2 hc) g

/-- **The Wiener–Khinchin theorem for processes, pointwise form.** If the covariance `C` is
integrable, the expected periodogram of the centred sample functions converges to the spectral
density `𝓕 C ξ` at every frequency `ξ` as the observation time grows. -/
theorem tendsto_integral_periodogram (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hC : Integrable (stationaryCov Z P)) (ξ : ℝ) :
    Tendsto (fun T ↦ ∫ ω, periodogram (fun t ↦ ((Z t ω - P[Z t] : ℝ) : ℂ)) T ξ ∂P) atTop
      (𝓝 (𝓕 (fun τ ↦ (stationaryCov Z P τ : ℂ)) ξ).re) := by
  have h := hZ.isInnerStationary_centeredLp.tendsto_periodogram
    (hZ.continuousAt_centeredLp_zero_iff.2 hc)
  simp only [funext hZ.autocov_centeredLp, hZ.periodogram_centeredLp hc hm] at h
  exact h hC.ofReal ξ

/-! ### The law of large numbers -/

/-- Almost every sample function of a mean-square continuous stationary process is integrable on
every bounded interval. -/
theorem ae_intervalIntegrable (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) (a b : ℝ) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun t ↦ Z t ω) volume a b := by
  have hi := intervalIntegrable_iff.1 ((hZ.continuous_centeredLp hc).intervalIntegrable
    (μ := volume) a b)
  filter_upwards [hi.ae_integrable_of_ae_eq_Lp (hZ.aestronglyMeasurable_centered hm _)
    (ae_of_all _ fun t ↦ hZ.isSecondOrderField.coeFn_centeredLp t)] with ω hω
  have hω' : IntervalIntegrable (fun t ↦ Z t ω - P[Z t]) volume a b :=
    intervalIntegrable_iff.2 (by simpa [IntegrableOn] using hω.re)
  simp only [hZ.integral_eq _ 0] at hω'
  simpa using hω'.add (intervalIntegrable_const (c := P[Z 0]))

/-- **The mean square error of the time average.** As the observation time `T` grows, the mean
square distance of the time average `T⁻¹ ∫₀ᵀ Z t dt` to the mean of the process converges to the
spectral mass at frequency `0`. -/
theorem tendsto_integral_sq_average_sub (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) :
    Tendsto (fun T : ℝ ↦ ∫ ω, (T⁻¹ * (∫ t in (0 : ℝ)..T, Z t ω) - P[Z 0]) ^ 2 ∂P) atTop
      (𝓝 ((spectralMeasure hZ.isSecondOrderField.centeredLp).real {0})) := by
  refine (hZ.isInnerStationary_centeredLp.tendsto_periodogram_div
    (hZ.continuousAt_centeredLp_zero_iff.2 hc) 0).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  rw [hZ.periodogram_centeredLp hc hm, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hZ.ae_intervalIntegrable hc hm 0 T] with ω hω
  simp only [periodogram_def, ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
    one_smul, intervalIntegral.integral_ofReal, norm_real, Real.norm_eq_abs, sq_abs,
    hZ.integral_eq _ 0]
  rw [intervalIntegral.integral_sub hω intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp

/-- **The mean-square law of large numbers.** The time averages `T⁻¹ ∫₀ᵀ Z t dt` converge in mean
square to the mean of the process exactly when the averages of its covariance tend to `0`. -/
theorem tendsto_integral_sq_average_sub_zero_iff (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) :
    Tendsto (fun T : ℝ ↦ ∫ ω, (T⁻¹ * (∫ t in (0 : ℝ)..T, Z t ω) - P[Z 0]) ^ 2 ∂P) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, stationaryCov Z P t) atTop (𝓝 0) := by
  have h := hZ.tendsto_integral_sq_average_sub hc hm
  have hC := hZ.isInnerStationary_centeredLp.tendsto_average_exp_mul_autocov_zero_iff
    (hZ.continuousAt_centeredLp_zero_iff.2 hc) 0
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
    hZ.autocov_centeredLp, intervalIntegral.integral_ofReal] at hC
  rw [← tendsto_ofReal_iff (f := fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, stationaryCov Z P t)]
  simp only [ofReal_mul, ofReal_inv, ofReal_zero]
  rw [hC, ← measureReal_eq_zero_iff]
  exact ⟨tendsto_nhds_unique h, fun h0 ↦ by rwa [h0] at h⟩

end IsSecondOrderStationary

end TauCeti
