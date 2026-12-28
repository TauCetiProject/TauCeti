/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.CenteredLp
public import TauCeti.Probability.RandomField.MeanSquareContinuity
public import TauCeti.Probability.StationaryProcess.WienerKhinchin
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant

/-!
# The spectral measure of a second-order stationary process

Let `Z : ℝ → Ω → ℝ` be a second-order stationary process over a finite measure `P`, with
stationary covariance `C(τ) = cov(Z τ, Z 0)`. The centred process `X t = Z t - E Z t` is a
stationary family of vectors in `L²(P; ℂ)`
(`TauCeti.IsSecondOrderStationary.isInnerStationary_centeredLp`), and this file translates the
hypotheses and the spectral measure of the theory of stationary families into probabilistic terms.
The autocovariance of `X` is `C`, and `X` is continuous at `0` exactly when `Z` is mean-square
continuous. The spectral measure `μ` of `X` is then a finite measure on the line of ordinary
frequencies, symmetric because `Z` is real, with `C(τ) = ∫ cos (2πτξ) dμ(ξ)`; if `C` is integrable,
`μ` has the density `𝓕 C`.

## Main results

* `TauCeti.IsSecondOrderStationary.autocov_centeredLp`: the autocovariance of the centred process
  is the stationary covariance.
* `TauCeti.IsSecondOrderStationary.continuousAt_centeredLp_zero_iff`: the centred process is
  continuous at `0` in `L²(P; ℂ)` exactly when `Z` is mean-square continuous.
* `TauCeti.IsSecondOrderStationary.isNegInvariant_spectralMeasure`: the spectral measure of a real
  process is symmetric.
* `TauCeti.IsSecondOrderStationary.stationaryCov_eq_integral_cos_spectralMeasure`: the spectral
  measure represents the covariance.
* `TauCeti.IsSecondOrderStationary.spectralMeasure_eq_withDensity`: the spectral density of a
  process with integrable covariance.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorems 4:3 and 4:4, pp. 83–86, in angular frequency.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped FourierTransform

namespace TauCeti

namespace IsSecondOrderStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Z : ℝ → Ω → ℝ}

/-- The autocovariance of the centred process in `L²(P; ℂ)` is the stationary covariance of the
process. -/
@[simp]
theorem autocov_centeredLp (hZ : IsSecondOrderStationary Z P) (τ : ℝ) :
    autocov hZ.isSecondOrderField.centeredLp τ = stationaryCov Z P τ := by
  rw [autocov_def, IsSecondOrderField.inner_centeredLp, covariance_comm, stationaryCov_def]

/-- The centred process is continuous at time `0` in `L²(P; ℂ)` exactly when the process is
mean-square continuous. -/
theorem continuousAt_centeredLp_zero_iff (hZ : IsSecondOrderStationary Z P) :
    ContinuousAt hZ.isSecondOrderField.centeredLp 0 ↔ IsMeanSquareContinuous Z P := by
  rw [← hZ.isInnerStationary_centeredLp.continuousAt_autocov_zero_iff,
    hZ.isMeanSquareContinuous_iff_continuousAt, funext hZ.autocov_centeredLp]
  exact Filter.tendsto_ofReal_iff

/-- The centred process of a mean-square continuous stationary process is continuous in
`L²(P; ℂ)`. -/
theorem continuous_centeredLp (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P) : Continuous hZ.isSecondOrderField.centeredLp :=
  hZ.isInnerStationary_centeredLp.continuous_of_continuousAt_zero
    (hZ.continuousAt_centeredLp_zero_iff.2 hc)

/-- The spectral measure of a real mean-square continuous stationary process, on the line of
ordinary frequencies, is symmetric. -/
theorem isNegInvariant_spectralMeasure (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P) :
    (spectralMeasure hZ.isSecondOrderField.centeredLp).IsNegInvariant := by
  refine isNegInvariant_iff_forall_charFun_im_eq_zero.2 fun t ↦ ?_
  have ht : t = 2 * π * (t / (2 * π)) := by field_simp
  rw [ht, hZ.isInnerStationary_centeredLp.charFun_spectralMeasure
    (hZ.continuousAt_centeredLp_zero_iff.2 hc), hZ.autocov_centeredLp, Complex.ofReal_im]

/-- **The spectral measure represents the covariance.** The covariance of a mean-square continuous
stationary process is `C(τ) = ∫ cos (2πτξ) dμ(ξ)`, with `μ` its spectral measure. -/
theorem stationaryCov_eq_integral_cos_spectralMeasure (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P) (τ : ℝ) :
    stationaryCov Z P τ =
      ∫ ξ, Real.cos (2 * π * τ * ξ) ∂spectralMeasure hZ.isSecondOrderField.centeredLp := by
  rw [integral_cos_mul_eq_re_charFun, hZ.isInnerStationary_centeredLp.charFun_spectralMeasure
    (hZ.continuousAt_centeredLp_zero_iff.2 hc), hZ.autocov_centeredLp, Complex.ofReal_re]

/-- **The spectral density of a stationary process.** If the covariance `C` of a mean-square
continuous stationary process is integrable, its spectral measure has the density `𝓕 C`. -/
theorem spectralMeasure_eq_withDensity (hZ : IsSecondOrderStationary Z P)
    (hc : IsMeanSquareContinuous Z P) (hC : Integrable (stationaryCov Z P)) :
    spectralMeasure hZ.isSecondOrderField.centeredLp =
      volume.withDensity fun ξ ↦
        ENNReal.ofReal (𝓕 (fun τ ↦ (stationaryCov Z P τ : ℂ)) ξ).re := by
  have h := hZ.isInnerStationary_centeredLp.spectralMeasure_eq_withDensity_fourier
    (hZ.continuousAt_centeredLp_zero_iff.2 hc)
  rw [funext hZ.autocov_centeredLp] at h
  exact h hC.ofReal

end IsSecondOrderStationary

end TauCeti
