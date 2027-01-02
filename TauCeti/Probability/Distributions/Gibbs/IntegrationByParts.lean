/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Probability.Distributions.Gibbs.Potential
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts against the Gibbs law

For a potential `V` of class `C¹` on a finite-dimensional real normed space whose `volume` is an
additive Haar measure, the Gibbs law `μ = gibbsMeasure V` has density proportional to `exp (-V)`.
Integrating by parts against this density moves a derivative off a compactly supported test
function `u` onto the density, whose derivative is `-exp (-V) DV / Z`:
`∫ Du(x) v dμ = ∫ DV(x) v · u dμ` in every direction `v`.

## Main results

* `TauCeti.integral_fderiv_apply_gibbsMeasure`: integration by parts against the Gibbs law,
  `∫ Du(x) v dμ = ∫ DV(x) v · u dμ` for `u` of class `C¹` with compact support.
-/

public section

open MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {V u : E → ℝ}

/-- **Integration by parts against the Gibbs law** `μ`: for `V` of class `C¹` and `u` of class `C¹`
with compact support, `∫ Du(x) v dμ = ∫ DV(x) v · u dμ` in every direction `v`. -/
theorem integral_fderiv_apply_gibbsMeasure (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (v : E) :
    ∫ x, fderiv ℝ u x v ∂gibbsMeasure V = ∫ x, fderiv ℝ V x v * u x ∂gibbsMeasure V := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := volume)
    (ContinuousLinearMap.mul ℝ ℝ) (f := fun x ↦ Real.exp (-V x) / ∫ y, Real.exp (-V y))
    (fun _ _ ↦ (hV.neg.exp.div_const _).contDiffAt) hu huc v
  simp only [ContinuousLinearMap.mul_apply',
    fun x ↦ (hasFDerivAt_gibbsDensity (V := V) (hV.differentiable one_ne_zero x)).fderiv] at h
  simp only [integral_gibbsMeasure, smul_eq_mul, h, neg_smul, neg_apply, smul_apply, neg_mul,
    integral_neg, neg_neg]
  congr 1 with x
  ring

end TauCeti
