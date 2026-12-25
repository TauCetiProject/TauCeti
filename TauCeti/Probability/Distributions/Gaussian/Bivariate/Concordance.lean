/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Bivariate.Plackett
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Concordance of the standard bivariate normal law

For fixed real thresholds, Plackett's identity
(`TauCeti.Probability.hasDerivAt_bivariateNormalCdf`) gives a positive correlation
derivative on `(-1, 1)`. Weak continuity of the Gaussian laws gives
`TauCeti.Probability.continuousOn_bivariateNormalCdf` on `[-1, 1]` since each marginal
remains atomless even at the two singular laws.

`TauCeti.Probability.strictMonoOn_bivariateNormalCdf_and_endpoints` combines strict
increase with the Fréchet bounds attained at the endpoints, as computed in
`TauCeti.Probability.bivariateNormalCdf_neg_one` and `TauCeti.Probability.bivariateNormalCdf_one`.

## References

* R. L. Plackett, *A reduction formula for normal multivariate integrals*,
  Biometrika **41** (1954), 351–360, for the correlation derivative.
* C. Meyer, *The bivariate normal copula*, arXiv:0912.2816v1, p. 3, for the concordance
  ordering and equation (2.5) for Plackett's identity.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- The distribution function is continuous in the correlation on the closed interval
`[-1, 1]`, including at both singular laws. -/
theorem continuousOn_bivariateNormalCdf (h k : ℝ) :
    ContinuousOn (fun r ↦ bivariateNormalCdf r h k) (Icc (-1) 1) := by
  have hpsd (r : Icc (-1 : ℝ) 1) : (corrMatrix2 r).PosSemidef :=
    posSemidef_corrMatrix2_iff.mpr (abs_le.mpr r.property)
  have hlaw : Continuous (fun r : Icc (-1 : ℝ) 1 ↦
      (multivariateGaussian 0 (corrMatrix2 r)).toProbabilityMeasure) := by
    refine continuous_const.multivariateGaussian ?_ hpsd
    simp only [corrMatrix2_def]
    fun_prop
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro r
  let A := {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ h ∧ x 1 ≤ k}
  have hnull : multivariateGaussian 0 (corrMatrix2 r) (frontier A) = 0 := by
    -- Each half-space has null boundary even when the joint law is singular.
    simp only [A, ofPred_and]
    apply null_frontier_inter
    all_goals
      refine measure_mono_null (frontier_le_subset_eq (PiLp.continuous_apply 2 _ _)
        continuous_const) (measure_eq_zero_iff_ae_notMem.mpr ?_)
      simp only [mem_ofPred_eq]
      exact ae_eval_ne_multivariateGaussian (hpsd r) 0 (by simp) _
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (hlaw.tendsto r) (E := A) (by simpa only [Measure.coe_toProbabilityMeasure] using hnull)
  simpa only [ContinuousAt, domRestrict_def, bivariateNormalCdf_def, measureReal_def,
    Function.comp_def, Measure.coe_toProbabilityMeasure, A] using
    (ENNReal.tendsto_toReal (measure_ne_top _ A)).comp ht

/-- **Concordance ordering and the Fréchet endpoints.** At every pair of real thresholds
the bivariate normal distribution function increases strictly from the lower Fréchet
bound at correlation `-1` to the upper bound at correlation `1`. -/
theorem strictMonoOn_bivariateNormalCdf_and_endpoints (h k : ℝ) :
    StrictMonoOn (fun r ↦ bivariateNormalCdf r h k) (Icc (-1) 1) ∧
      bivariateNormalCdf 1 h k = cdf (gaussianReal 0 1) (min h k) ∧
      bivariateNormalCdf (-1) h k =
        max (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) k - 1) 0 := by
  refine ⟨?_, bivariateNormalCdf_one h k, bivariateNormalCdf_neg_one h k⟩
  exact strictMonoOn_Icc_of_hasDerivAt_pos (f' := fun r ↦ bivariateNormalPDFReal r h k)
    (continuousOn_bivariateNormalCdf h k)
    (fun _ hr ↦ hasDerivAt_bivariateNormalCdf (abs_lt.mpr hr) h k)
    (fun _ hr ↦ bivariateNormalPDFReal_pos_iff.mpr (abs_lt.mpr hr))

end TauCeti.Probability
