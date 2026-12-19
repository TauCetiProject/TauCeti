/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.FixedSet
public import TauCeti.Geometry.RicciFlow.Scalar.Continuity
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fixed-set volume evolution on closed Ricci-flow intervals

For a smooth Ricci flow on a closed interval, the volume of a measurable set contained in a
compact set has within-interval derivative equal to minus its integrated scalar curvature.
When the initial time is strictly less than the final time, the equation holds at the initial
time from the right and at the final time from the left. A singleton interval has no unique
within-set derivative. The manifold may have boundary, and no extension of the flow is needed.
Integrating the equation gives the volume change between the two times. The continuity of
integrated scalar curvature used for these results holds on any convex set of times.

## References

* E. Cabezas-Rivas and B. Wilking, *How to produce a Ricci flow via Cheeger–Gromoll
  exhaustion*, Equation (4.2) in the proof of Proposition 4.3.
  https://arxiv.org/abs/1107.0606v3
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S K : Set M}

variable {a b t : ℝ} {J : Set ℝ}

/-- The integral of scalar curvature over a fixed measurable subset of a compact set varies
continuously on a convex time set of a smooth Ricci flow. -/
theorem IsRicciFlowOn.continuousOn_setIntegral_scalarCurvature
    (hflow : IsRicciFlowOn g J) (hJ : Convex ℝ J)
    (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K) :
    ContinuousOn (fun t ↦ ∫ x in WithMetric.ofWithMetric ⁻¹' S, (g t).scalarCurvature x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) J :=
  hflow.isSmoothMetricFamilyOn.continuousOn_setIntegral_riemannianVolume
    hS hK hK.isClosed.measurableSet hSK
    ((hflow.continuousOn_scalarCurvature hJ).mono (prod_mono_right (subset_univ K)))

/-- The fixed-set volume equation uses the within-interval derivative on a closed time slab.
If `a < b`, this gives the one-sided derivative at either endpoint without extending the flow. -/
theorem IsRicciFlowOn.hasDerivWithinAt_riemannianVolume_real_Icc
    (hflow : IsRicciFlowOn g (Icc a b)) (ht : t ∈ Icc a b)
    (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K) :
    HasDerivWithinAt (fun τ ↦
      (riemannianVolume I (WithMetric (g τ))).real (WithMetric.ofWithMetric ⁻¹' S))
      (-(∫ x in WithMetric.ofWithMetric ⁻¹' S, (g t).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))) (Icc a b) t := by
  apply hasDerivWithinAt_Icc_of_continuousOn
    (hflow.isSmoothMetricFamilyOn.continuousOn_riemannianVolume_real
      hS hK hK.isClosed.measurableSet hSK)
    (hflow.continuousOn_setIntegral_scalarCurvature (convex_Icc a b) hS hK hSK).neg
    _ ht
  intro s hs
  exact hflow.hasDerivAt_riemannianVolume_real (by simpa only [interior_Icc] using hs) hS hK hSK

/-- On a compact manifold the total-volume equation holds within a closed flow interval.
If `a < b`, the derivative at either endpoint is one-sided. -/
theorem IsRicciFlowOn.hasDerivWithinAt_riemannianTotalVolume_Icc [CompactSpace M]
    (hflow : IsRicciFlowOn g (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun τ ↦ riemannianTotalVolume I (WithMetric (g τ)))
      (-(∫ x : WithMetric (g t), (g t).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))) (Icc a b) t := by
  simpa only [riemannianTotalVolume_def, preimage_univ, Measure.restrict_univ] using
    hflow.hasDerivWithinAt_riemannianVolume_real_Icc (S := univ) ht MeasurableSet.univ
      isCompact_univ subset_rfl

/-- The decrease of fixed-set volume is the time integral of its integrated scalar curvature
over a closed Ricci-flow interval. -/
theorem IsRicciFlowOn.riemannianVolume_real_sub_riemannianVolume_real_eq_integral_scalarCurvature
    (hflow : IsRicciFlowOn g (Icc a b)) (hab : a ≤ b)
    (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K) :
    (riemannianVolume I (WithMetric (g a))).real (WithMetric.ofWithMetric ⁻¹' S) -
      (riemannianVolume I (WithMetric (g b))).real (WithMetric.ofWithMetric ⁻¹' S) =
        ∫ t in a..b, ∫ x in WithMetric.ofWithMetric ⁻¹' S, (g t).scalarCurvature x.ofWithMetric
          ∂riemannianVolume I (WithMetric (g t)) := by
  rcases hab.lt_or_eq with hab | rfl
  swap
  · simp
  have hcurv := hflow.continuousOn_setIntegral_scalarCurvature (convex_Icc a b) hS hK hSK
  have hint := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le hcurv.neg
  have hcont := hflow.isSmoothMetricFamilyOn.continuousOn_riemannianVolume_real
    hS hK hK.isClosed.measurableSet hSK
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont
    (fun _ ht ↦ hflow.hasDerivAt_riemannianVolume_real
      (by simpa only [interior_Icc] using ht) hS hK hSK)
    hint
  rw [intervalIntegral.integral_neg] at h
  linarith only [h]

end TauCeti
