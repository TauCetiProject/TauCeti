/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StationaryProcess.Atoms
public import TauCeti.Probability.StationaryProcess.SecondOrder

/-!
# The expected periodogram of a stationary process

The periodogram over `[0, T]`, for `T > 0`, of a family `X` of vectors in `L²(P)` is the squared
norm of its finite Fourier integral, a Bochner integral in `L²(P)`, divided by `T`. The
periodogram of a random process is instead computed on each sample function `t ↦ Y t ω`
by an ordinary time integral, and its expectation is taken afterwards. The two agree when the
sample functions represent an interval integrable family in `L²(P)` and are almost everywhere
strongly measurable jointly in `(t, ω)`
(`IntervalIntegrable.periodogram_eq_integral_periodogram`). This file applies that identity to
centred second-order processes, and states the Wiener–Khinchin theorem and the mean-square law of
large numbers for second-order stationary processes in terms of their sample functions.

Let `Z : ℝ → Ω → ℝ` be a mean-square continuous, second-order stationary process over a finite
measure `P`, for which `(t, ω) ↦ Z t ω` is almost everywhere strongly measurable on the product
space. Let `C(τ) = cov(Z τ, Z 0)` be its covariance and `μ` its spectral measure, that of the
centred process `t ↦ Z t - E Z t` (`TauCeti.IsSecondOrderField.centeredLp`). Here `E` is the
integral against `P`, not divided by the mass of `P`. When `P` is a probability measure, `E Z t` is
the mean of `Z t` and the centred process has mean zero; for other finite measures neither need
hold, and "centred" only names the subtraction of `E Z t`.

## Main results

* `TauCeti.IsSecondOrderField.periodogram_centeredLp`: the periodogram of the centred process in
  `L²(P; ℂ)` is the expected periodogram of the centred sample functions, stationary or not.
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

variable [IsFiniteMeasure P] {Z : ℝ → Ω → ℝ}

/-- Let `Z` be a mean-square continuous second-order process for which `(t, ω) ↦ Z t ω` is almost
everywhere strongly measurable on the product space. The periodogram of the centred process in
`L²(P; ℂ)` is the expected periodogram of the centred sample functions `t ↦ Z t ω - E Z t`. -/
theorem IsSecondOrderField.periodogram_centeredLp (hZ : IsSecondOrderField Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) (T ξ : ℝ) :
    periodogram hZ.centeredLp T ξ =
      ∫ ω, periodogram (fun t ↦ ((Z t ω - P[Z t] : ℝ) : ℂ)) T ξ ∂P := by
  have hm' := hm.mono_measure (Measure.prod_mono
    (Measure.restrict_le_self (s := Set.uIoc 0 T)) (le_refl P))
  exact ((hZ.continuous_centeredLp hc).intervalIntegrable _ _).periodogram_eq_integral_periodogram
    (Y := fun t ω ↦ ((Z t ω - P[Z t] : ℝ) : ℂ))
    (continuous_ofReal.comp_aestronglyMeasurable (hm'.sub hm'.integral_prod_right'.comp_fst))
    (ae_of_all _ hZ.coeFn_centeredLp) ξ

namespace IsSecondOrderStationary

/-- **The Wiener–Khinchin theorem for processes, weak form.** The expected periodograms of the
centred sample functions converge weakly to the spectral measure as the observation time grows. -/
theorem tendsto_integral_mul_integral_periodogram (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun T ↦ ∫ ξ, g ξ * ∫ ω, periodogram (fun t ↦ ((Z t ω - P[Z t] : ℝ) : ℂ)) T ξ ∂P)
      atTop (𝓝 (∫ ξ, g ξ ∂spectralMeasure hZ.isSecondOrderField.centeredLp)) := by
  simpa only [hZ.isSecondOrderField.periodogram_centeredLp hc hm] using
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
  simp only [funext hZ.isSecondOrderField.autocov_centeredLp,
    hZ.isSecondOrderField.periodogram_centeredLp hc hm] at h
  exact h hC.ofReal ξ

/-! ### The law of large numbers -/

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
  rw [hZ.isSecondOrderField.periodogram_centeredLp hc hm, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hZ.isSecondOrderField.ae_intervalIntegrable hc hm 0 T] with ω hω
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
    hZ.isSecondOrderField.autocov_centeredLp, intervalIntegral.integral_ofReal] at hC
  rw [← tendsto_ofReal_iff (f := fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, stationaryCov Z P t)]
  simp only [ofReal_mul, ofReal_inv, ofReal_zero]
  rw [hC, ← measureReal_eq_zero_iff]
  exact ⟨tendsto_nhds_unique h, fun h0 ↦ by rwa [h0] at h⟩

end IsSecondOrderStationary

end TauCeti
