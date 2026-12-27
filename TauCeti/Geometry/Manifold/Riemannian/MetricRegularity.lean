/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Lower regularity of a smooth Riemannian metric

A smooth Riemannian metric on the tangent bundle of a manifold is of class `C^1` and `C^2`. Mathlib
has this for every Riemannian vector bundle (`IsContMDiffRiemannianBundle.of_le`). On a homogeneous
space `G ⧸ K`, instance search does not find the two cases within its limits. The statements here
are for use as local instances in files on homogeneous spaces.

## Main results

* `IsContMDiffRiemannianBundle.toOneTangentOfInfty`: a smooth metric is `C^1`.
* `IsContMDiffRiemannianBundle.toTwoTangentOfInfty`: a smooth metric is `C^2`.
-/

public section

open Bundle
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth metric on the tangent bundle is `C^1`. -/
theorem IsContMDiffRiemannianBundle.toOneTangentOfInfty :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  .of_le (n := ∞) (by simp)

/-- A smooth metric on the tangent bundle is `C^2`. -/
theorem IsContMDiffRiemannianBundle.toTwoTangentOfInfty :
    IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
  .of_le (n := ∞) (by simp)
