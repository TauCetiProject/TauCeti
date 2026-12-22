/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.MeanSquareContinuity
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant

/-!
# The spectral measure of a stationary random field

Let `Z` be a mean-square continuous second-order stationary random field on a finite-dimensional
real inner product space `E`, with stationary covariance `C(h) = cov(Z h, Z 0)`. Then `C` is
continuous and positive definite, so by Bochner's theorem it is the characteristic function
`C(h) = ∫ exp(i⟪ω, h⟫) dF(ω)` of a unique finite measure `F` on `E`, the **spectral measure** of
`Z`. Since `C` is real, `F` is invariant under `ω ↦ -ω`, its total mass is the variance `C(0)`,
and `C(h) = ∫ cos⟪h, ω⟫ dF(ω)`
(`TauCeti.IsSecondOrderStationary.existsUnique_spectralMeasure`).

Conversely, every finite measure `F` invariant under negation is the spectral measure of a
mean-square continuous field: the coordinate process under a centred Gaussian law with stationary
covariance `h ↦ charFun F h`
(`MeasureTheory.Measure.exists_isGaussianProcess_charFun_eq_stationaryCov`). The two results
together identify the covariances of mean-square continuous second-order stationary fields on `E`
with the characteristic functions of finite symmetric measures. For a centred field, the spectral
measure is the control measure of the spectral representation of the field
(`TauCeti.exists_spectralRepresentation`, whose spectral-measure hypothesis the first result
supplies).

Spectral measures are on the angular-frequency side, in Mathlib's convention
`charFun F h = ∫ exp(i⟪ω, h⟫) dF(ω)`.

## Main results

* `TauCeti.IsSecondOrderStationary.existsUnique_spectralMeasure`: existence and uniqueness of the
  spectral measure of a mean-square continuous second-order stationary field, with its symmetry,
  total mass and cosine form.
* `MeasureTheory.Measure.exists_isGaussianProcess_charFun_eq_stationaryCov`: every finite
  symmetric measure is the spectral measure of a centred, mean-square continuous, stationary
  Gaussian field.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §2.5,
  Theorem 1, p. 24.
* E. Spodarev (ed.), *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in
  Mathematics 2068, Springer, 2013, chapter 9 by A. Bulinski and E. Spodarev, Remark 9.4, p. 310.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, (1.2), p. 5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

/-- **The spectral measure of a stationary field.** The stationary covariance `C` of a mean-square
continuous second-order stationary field on a finite-dimensional real inner product space is the
characteristic function of a unique finite measure `F`, its spectral measure. Every finite measure
with characteristic function `C` is invariant under negation, has total mass `C(0)`, and
represents `C` as `C(h) = ∫ cos⟪h, ω⟫ dF(ω)`. Stein, §2.5, Theorem 1, p. 24; Spodarev, Remark 9.4,
p. 310. -/
theorem IsSecondOrderStationary.existsUnique_spectralMeasure [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : E → Ω → ℝ} (hZ : IsSecondOrderStationary Z P)
    (hms : IsMeanSquareContinuous Z P) :
    (∃! F : Measure E, IsFiniteMeasure F ∧ ∀ h, charFun F h = stationaryCov Z P h) ∧
      ∀ F : Measure E, IsFiniteMeasure F → (∀ h, charFun F h = stationaryCov Z P h) →
        F.IsNegInvariant ∧ F.real Set.univ = stationaryCov Z P 0 ∧
          ∀ h, stationaryCov Z P h = ∫ ω, Real.cos ⟪h, ω⟫ ∂F := by
  have hpd := hZ.isPositiveDefiniteSub_stationaryCov
  have hC : Continuous (stationaryCov Z P) := continuous_of_isPositiveDefiniteSub hpd
    (hZ.isMeanSquareContinuous_iff_continuousAt.1 hms)
  refine ⟨?_, fun F hF hFC ↦ ⟨?_, ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨F, ⟨hF, hFC⟩, huniq⟩ :=
      (bochner_charFun fun h ↦ (stationaryCov Z P h : ℂ)).1 ⟨by fun_prop, hpd⟩
    exact ⟨F, ⟨hF, congrFun hFC⟩, fun F' ⟨hF', hF'C⟩ ↦ huniq F' ⟨hF', funext hF'C⟩⟩
  · exact isNegInvariant_iff_forall_charFun_im_eq_zero.2 fun h ↦ by
      rw [hFC, Complex.ofReal_im]
  · exact_mod_cast (charFun_zero F).symm.trans (hFC 0)
  · simp_rw [fun ω : E ↦ real_inner_comm ω h]
    rw [integral_cos_inner_eq_re_charFun, hFC, Complex.ofReal_re]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **Every finite symmetric measure is a spectral measure.** For a measure `F` on a real inner
product space `E` that is invariant under negation, there is a probability measure on `E → ℝ`
under which the coordinate process is a centred, second-order stationary, mean-square continuous
Gaussian field whose stationary covariance is the characteristic function of `F`. (If `F` is not
finite, its characteristic function is `0` by convention.) -/
theorem exists_isGaussianProcess_charFun_eq_stationaryCov (F : Measure E) [F.IsNegInvariant] :
    ∃ P : Measure (E → ℝ), IsProbabilityMeasure P ∧
      IsGaussianProcess (fun t (ω : E → ℝ) ↦ ω t) P ∧ (∀ t, ∫ ω, ω t ∂P = 0) ∧
      IsSecondOrderStationary (fun t (ω : E → ℝ) ↦ ω t) P ∧
      IsMeanSquareContinuous (fun t (ω : E → ℝ) ↦ ω t) P ∧
      ∀ h, charFun F h = stationaryCov (fun t (ω : E → ℝ) ↦ ω t) P h := by
  -- The characteristic function of a symmetric measure is real.
  have hreal (h : E) : ((charFun F h).re : ℂ) = charFun F h := by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [← charFun_neg_measure, Measure.neg_eq_self]
  have hpd : IsPositiveDefiniteSub fun h ↦ ((charFun F h).re : ℂ) := by
    simpa only [hreal] using isPositiveDefiniteSub_charFun (μ := F)
  obtain ⟨P, hP, hG, hmean, hZ, hcov⟩ := exists_isGaussianProcess_stationaryCov _ hpd
  refine ⟨P, hP, hG, hmean, hZ, hZ.isMeanSquareContinuous_iff_continuousAt.2 ?_, fun h ↦ ?_⟩
  · rw [hcov]
    exact (Complex.continuous_re.comp continuous_charFun_of_opensMeasurableSpace).continuousAt
  · rw [hcov, hreal]

end MeasureTheory.Measure
