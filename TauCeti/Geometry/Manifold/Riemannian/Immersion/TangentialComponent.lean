/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Tangential components of fields along immersions

The metric adjoint of an isometric differential pulls the tangential component of an ambient
vector back to the source. On fields this operation preserves compact support, as needed for
integrating the divergence of the tangential component in the first variation of volume.
-/

public section

open Bundle Function
open scoped InnerProductSpace Manifold Topology

section

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {x : M} {X : ∀ y, TangentSpace J (f y)}

namespace TauCeti

/-- For an isometric differential, its adjoint recovers the tangential component in the
source tangent space. Pushing that vector back to the ambient tangent space and adding the
normal projection gives the original vector. -/
theorem mfderiv_adjoint_add_starProjection_orthogonalNormalSpace
    (hg : ∀ v w : TangentSpace I x,
      ⟪v, w⟫_ℝ = ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ)
    (W : TangentSpace J (f x)) :
    mfderiv I J f x ((mfderiv I J f x).adjoint W) +
      (orthogonalNormalSpace I J f x).starProjection W = W := by
  have hiso : Isometry (mfderiv I J f x) :=
    ((mfderiv I J f x).toLinearMap.isometryOfInner fun v w ↦ (hg v w).symm).isometry
  have hp := congrArg (fun A : TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) ↦ A W)
    (ContinuousLinearMap.comp_adjoint_eq_starProjection_range hiso)
  rw [← ContinuousLinearMap.comp_apply, hp, starProjection_orthogonalNormalSpace]
  exact Submodule.starProjection_add_starProjection_orthogonal W

end TauCeti

/-- Pulling an ambient field along an immersion back by the metric adjoint differential
preserves compact support. -/
theorem HasCompactSupport.mfderiv_adjoint_apply (hX : HasCompactSupport (β := F) X) :
    HasCompactSupport (β := E) (fun y ↦ (mfderiv I J f y).adjoint (X y)) := by
  refine hX.of_isClosed_subset isClosed_closure (closure_mono ?_)
  intro y hy
  by_contra hzero
  apply hy
  dsimp only
  have hXzero : X y = (0 : TangentSpace J (f y)) := notMem_support.mp hzero
  rw [hXzero]
  exact (mfderiv I J f y).adjoint.map_zero

end
