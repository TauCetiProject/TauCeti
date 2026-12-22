/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Family
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-!
# Pullback of a Ricci flow by a fixed map

A fixed smooth map with invertible differential pulls back a Ricci flow
to a Ricci flow on the same time set.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {g : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {s : Set ℝ} {f : M → N}

/-- A fixed smooth map with invertible differential pulls back the metric and its Ricci
velocity, preserving the Ricci-flow equation on the original time set. -/
theorem IsRicciFlowOn.pullback (hg : IsRicciFlowOn g s) (hf : ContMDiff I J (∞ + 1) f)
    (hi : ∀ x, (mfderiv I J f x).IsInvertible) :
    IsRicciFlowOn (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective)) s := by
  refine ⟨hg.isSmoothMetricFamilyOn.pullback hf (fun x ↦ (hi x).injective), ?_⟩
  intro t ht x u v
  have hRic :
      ((g t).pullback f hf (fun x ↦ (hi x).injective)).ricciTensor x u v =
        (g t).ricciTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) := by
    simp only [ContMDiffRiemannianMetric.ricciTensor_def]
    exact (g t).ricciTensor_pullback_of_isInvertible hf hi x u v
  simp only [hRic, ContMDiffRiemannianMetric.pullback_inner]
  exact hg.hasDerivWithinAt t ht (f x) (mfderiv I J f x u) (mfderiv I J f x v)

end TauCeti
