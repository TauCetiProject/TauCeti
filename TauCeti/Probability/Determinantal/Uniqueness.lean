/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.PointProcess
import TauCeti.Probability.Determinantal.JointCountLaw
import TauCeti.Probability.RandomMeasure.CountLaw

/-!
# The kernel determines the law of a determinantal point process

Two determinantal point processes with the same kernel `K` with respect to the same σ-finite
measure `μ` have the same law, when `K` is almost everywhere positive semidefinite
(`TauCeti.IsDeterminantal.map_eq_map`). The processes may live on different sample spaces. No
integrability of the diagonal `K x x` is assumed: the state space is exhausted by bounded windows on
which the integral of the diagonal is finite, and on such windows the joint law of the counts is the
unique joint count law of the kernel (`TauCeti.IsJointCountLaw.unique`).

## Main results

* `TauCeti.IsDeterminantal.map_eq_map`: uniqueness of the law of a determinantal point process.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Lemma 4.2.6.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2020), Corollary 5.1.14.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

/-- **The kernel determines the law.** On a σ-compact R₁ space whose open sets are measurable, two
determinantal point processes with the same almost everywhere positive semidefinite kernel `K`, with
respect to the same σ-finite measure `μ`, have the same law. The diagonal of `K` need not be locally
integrable. -/
theorem IsDeterminantal.map_eq_map {Ω Ω' S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [TopologicalSpace S] [R1Space S] [SigmaCompactSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {P : Measure Ω} {P' : Measure Ω'} {N : Ω → PointMeasure S}
    {N' : Ω' → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} [SigmaFinite μ]
    (h : IsDeterminantal P N K μ) (h' : IsDeterminantal P' N' K μ) (hK : IsAEPSDKernel K μ) :
    P.map N = P'.map N' := by
  have := h.isProbabilityMeasure
  -- Test on windows `A i` of finite intensity, where the joint count law is unique.
  refine PointMeasure.map_eq_of_forall_map_toNat_count_eq
    (μ.withDensity fun x ↦ ENNReal.ofReal (RCLike.re (K x x))) h.measurable.aemeasurable
    h'.measurable.aemeasurable fun n A hA hAc hfin hd ↦ ?_
  have hfin' (i : Fin n) : ∫⁻ x in A i, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞ := by
    simpa only [withDensity_apply _ (hA i)] using (hfin i).ne
  exact (h.isJointCountLaw_map hK hA hAc hd hfin').unique
    (h'.isJointCountLaw_map hK hA hAc hd hfin')

end TauCeti
