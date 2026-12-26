/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Product
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Euclidean.Volume

/-!
# Reduced volume with a flat factor

The reduced-volume weight of the standard static Euclidean metric is measurable,
and its normalized volume is one. Thus taking the product with this metric
preserves reduced volume, in particular for the native cylinder metric.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SecondCountableTopology M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T τ R : ℝ} {p : M}

/-- A standard static Euclidean factor leaves normalized reduced volume unchanged. The varying
factor needs a continuous metric family, continuous scalar curvature bounded below on the slab,
and an almost everywhere measurable reduced-volume weight. Both reduced volumes vanish at
nonpositive times and on slabs outside the allowed time set. -/
theorem reducedVolume_prodTangentSpace_euclidean
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : F)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hRg : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hg₀ : ∀ t ∈ Icc (T - τ) T, ∀ z, R ≤ (g t).scalarCurvature z)
    (hm : AEMeasurable (fun q : WithMetric (g (T - τ)) ↦
      EReal.exp (-reducedDistance I g S T p q.ofWithMetric τ))
      (riemannianVolume I (WithMetric (g (T - τ))))) :
    reducedVolume (I.prod 𝓘(ℝ, F))
        (fun t ↦ (g t).prodTangentSpace ((riemannianMetricVectorSpace F).ofLE le_top))
        S T (p, x) τ = reducedVolume I g S T p τ := by
  by_cases hτ : 0 < τ
  swap
  · simp only [reducedVolume_eq_zero_of_nonpos (le_of_not_gt hτ)]
  by_cases hslab : Icc (T - τ) T ⊆ S
  swap
  · simp only [reducedVolume_eq_zero_of_not_subset hslab]
  have hflat (y : F) :
      ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).scalarCurvature y = 0 :=
    ContMDiffRiemannianMetric.scalarCurvature_riemannianMetricVectorSpace_ofLE le_top y
  have hcont : ContinuousOn
      (fun z : ℝ × F ↦ ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ) := by
    simp only [hflat, continuousOn_const]
  rw [reducedVolume_prodTangentSpace hg hRg hcont hg₀
    (R₂ := 0) (fun _ _ y ↦ (hflat y).ge) hm
    (ReducedGeometry.measurable_exp_neg_reducedDistance_euclidean x).aemeasurable,
    ReducedGeometry.reducedVolume_euclidean_eq_one x hτ hslab, mul_one]

end TauCeti.Manifold
