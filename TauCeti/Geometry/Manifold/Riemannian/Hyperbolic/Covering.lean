/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Complete
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Topology.Covering.Homeomorph

/-!
# Pulling back hyperbolic metrics along coverings

If `M` carries a complete smooth metric of constant curvature `-1` and `f : N → M` is a smooth
covering map with invertible differential, then `N` carries the pullback metric `f^* g`, which is
again a complete smooth metric of constant curvature `-1`.

This packages the R4.3 ingredients (pullback metric, completeness lifting along a covering, and
curvature preservation under local Riemannian isometries) into the bundled
`TauCeti.HyperbolicMetric` API.

## Main results

* `TauCeti.HyperbolicMetric.exists_pullback_of_isCoveringMap`: a covering of a hyperbolic manifold
  admits a hyperbolic metric given by pulling back the base metric.
-/

public section

open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

namespace HyperbolicMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [T3Space N] [PreconnectedSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [I.Boundaryless]

/-- **Pullback of a hyperbolic metric along a covering.** Let `g` be a complete smooth metric of
constant curvature `-1` on `M` and `f : N → M` a smooth covering map with invertible differential
and surjective image. Then the pullback `f^* g` is a complete smooth metric of constant curvature
`-1` on `N`. This is the bundled metric; its underlying smooth metric is
`g.metric.pullback f hf (fun x ↦ (hinv x).injective)`. -/
noncomputable def pullbackOfIsCoveringMap (g : HyperbolicMetric (I := I) (M := M))
    {f : N → M} (hf : ContMDiff I I (∞ + 1) f)
    (hinv : ∀ x, (mfderiv I I f x).IsInvertible)
    (hcov : IsCoveringMap f) (hsurj : Function.Surjective f) :
    HyperbolicMetric (I := I) (M := N) := by
  classical
  let g' : ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x) :=
    g.metric.pullback f hf (fun x ↦ (hinv x).injective)
  let : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.metric.toRiemannianMetric⟩
  have hlocal : IsLocalRiemannianIsometry I I f := by
    exact Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_pullback_of_isInvertible
      (g := g.metric) hf hinv
  refine ⟨g', ?_, ?_⟩
  · -- completeness of the pullback metric
    have hbase : ∀ y : M, IsGeodesicallyCompleteAt I M y := fun y ↦ by
      let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨g.metric.toRiemannianMetric⟩
      let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
      let : MetricSpace M := MetricSpace.ofRiemannianMetric I M
      let : CompleteSpace M := g.complete
      exact isGeodesicallyCompleteAt_of_completeSpace (I := I) (M := M) y
    have hc := Bundle.ContMDiffRiemannianMetric.completeSpace_pullback_of_isCoveringMap
      (g := g.metric) (f := f) hf hinv hcov hbase
    simpa [g', Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_pullback] using hc
  · -- curvature of the pullback metric
    rw [Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    have h := TauCeti.IsLocalRiemannianIsometry.isConstantCurvatureTensor_iff_of_surjective
      (f := f) hlocal hsurj (-1)
    exact h.mp fun y w u v ↦
      Bundle.ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq
        g.metric (-1) g.curvature y w u v

/-- **Pullback of a hyperbolic metric along a covering.** -/
theorem exists_pullback_of_isCoveringMap (g : HyperbolicMetric (I := I) (M := M))
    {f : N → M} (hf : ContMDiff I I (∞ + 1) f)
    (hinv : ∀ x, (mfderiv I I f x).IsInvertible)
    (hcov : IsCoveringMap f) (hsurj : Function.Surjective f) :
    Nonempty (HyperbolicMetric (I := I) (M := N)) :=
  ⟨pullbackOfIsCoveringMap g hf hinv hcov hsurj⟩

/-- The underlying smooth metric of `pullbackOfIsCoveringMap` is the pullback metric. -/
@[simp]
theorem pullbackOfIsCoveringMap_metric (g : HyperbolicMetric (I := I) (M := M))
    {f : N → M} (hf : ContMDiff I I (∞ + 1) f)
    (hinv : ∀ x, (mfderiv I I f x).IsInvertible)
    (hcov : IsCoveringMap f) (hsurj : Function.Surjective f) :
    (pullbackOfIsCoveringMap g hf hinv hcov hsurj).metric =
      g.metric.pullback f hf (fun x ↦ (hinv x).injective) := (rfl)

/-- The inner product of a pullback hyperbolic metric is the base inner product of the
differentials of the covering map. -/
theorem pullbackOfIsCoveringMap_inner (g : HyperbolicMetric (I := I) (M := M))
    {f : N → M} (hf : ContMDiff I I (∞ + 1) f)
    (hinv : ∀ x, (mfderiv I I f x).IsInvertible)
    (hcov : IsCoveringMap f) (hsurj : Function.Surjective f)
    (x : N) (v w : TangentSpace I x) :
    (pullbackOfIsCoveringMap g hf hinv hcov hsurj).metric.inner x v w =
      g.metric.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w) := by
  rw [pullbackOfIsCoveringMap_metric]
  exact Bundle.ContMDiffRiemannianMetric.pullback_inner _ _ _ _ _ _ _

/-- **Pullback of a hyperbolic metric along a smooth homeomorphism.** In particular this covers
transport along a diffeomorphism. -/
theorem exists_pullback_of_homeomorph (g : HyperbolicMetric (I := I) (M := M))
    (e : N ≃ₜ M) (he : ContMDiff I I (∞ + 1) (e : N → M))
    (hinv : ∀ x, (mfderiv I I (e : N → M) x).IsInvertible) :
    Nonempty (HyperbolicMetric (I := I) (M := N)) :=
  exists_pullback_of_isCoveringMap g he hinv e.isCoveringMap e.surjective

end HyperbolicMetric

end TauCeti

end

end
