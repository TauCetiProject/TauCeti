/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Regularity of a metric preserved by a map

Let `f : M → N` be a `C^(n+1)` map into a manifold `N` with a `C^n` Riemannian metric, and suppose
that the differential of `f` preserves the inner products of the tangent spaces of `M`. Then the
metric of `M` is the pullback of the metric of `N`, so it is `C^n`, whatever regularity was assumed
of it. In particular the metric of the source of an isometric immersion into a manifold with a
smooth metric is smooth.

## Main declarations

* `TauCeti.Manifold.isContMDiffRiemannianBundle_of_inner_mfderiv`: the metric of `M` is `C^n`
  when a `C^(n+1)` map into a manifold with a `C^n` metric preserves it.
-/

public section

open Bundle Manifold
open scoped ContDiff InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N}

/-- The metric of `M` is `C^n` when a `C^(n+1)` map from `M` into a manifold with a `C^n`
Riemannian metric preserves the inner products of the tangent spaces: it is the pullback of the
metric of the target. -/
theorem isContMDiffRiemannianBundle_of_inner_mfderiv {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)]
    (hf : ContMDiff I J (n + 1) f)
    (hiso : ∀ (x : M) (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
  ⟨_, fun x ↦ (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := J) (n := n)
    (F := F) (V := fun y : N ↦ TangentSpace J y)).contMDiffAt_pullback (hf x),
    fun x v w ↦ (hiso x v w).symm.trans
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner (IB := J) (n := n) (F := F)
        (V := fun y : N ↦ TangentSpace J y) (f x) (mfderiv I J f x v) (mfderiv I J f x w)).symm⟩

end TauCeti.Manifold
