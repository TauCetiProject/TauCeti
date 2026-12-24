/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# The maximum principle on Euclidean minimal immersions

On a manifold with a positive-dimensional minimal immersion `f` into a Euclidean space, the
squared norm `‖f‖²` is strictly subharmonic. It is the barrier required by the weak maximum
principle of `TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple`, so sub- and superharmonic
functions on a set of manifold-interior points with compact closure are bounded, from above and from
below respectively, by their frontier values.

## Main results

* `TauCeti.IsMinimalImmersion.le_of_laplaceBeltrami_nonneg_of_forall_mem_frontier_le`: the weak
  maximum principle for subharmonic functions.
* `TauCeti.IsMinimalImmersion.ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge`: the weak
  minimum principle for superharmonic functions.

Adapted from [Giada Franz’s formalization in ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/ecd310dd9297efd7c5ee2a7ef06d60d3bbdaeda7/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/ConvexHull/Basic.lean

## References

* Giada Franz's formalization in `riccardobrasca/ColdingMinicozziTheory`,
  `ForTauCeti/Geometry/Manifold/Riemannian/Immersion/ConvexHull/Basic.lean`, revision
  `ecd310dd9297efd7c5ee2a7ef06d60d3bbdaeda7` (Apache 2.0).

* T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, Graduate Studies in
  Mathematics 121, AMS, 2011, §1.3.
-/

public section

open Bundle CovariantDerivative Module Set
open scoped Manifold

namespace TauCeti.IsMinimalImmersion

open TauCeti.Manifold

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : M → F}

/-- For a positive-dimensional Euclidean minimal immersion, a continuous function on the compact
closure of a set of manifold-interior points is bounded above by its values on the frontier of that
set if it is `C²` and subharmonic on the set. -/
theorem le_of_laplaceBeltrami_nonneg_of_forall_mem_frontier_le
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0)
    {U : Set M} (hUc : IsCompact (closure U)) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x) (hwc : ContinuousOn w (closure U))
    (hΔ : ∀ x ∈ U, 0 ≤ laplaceBeltrami I w x)
    {m : ℝ} (hm : ∀ x ∈ frontier U, w x ≤ m) {x : M} (hx : x ∈ closure U) : w x ≤ m :=
  have hφ : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖f y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp h.contMDiff
  TauCeti.Manifold.le_of_laplaceBeltrami_nonneg_of_forall_mem_frontier_le hUc hUint hwc
    hφ.continuous.continuousOn hw (fun y _ ↦ hφ y) hΔ
    (fun y _ ↦ (h.contMDiff y).laplaceBeltrami_norm_sq_pos_of_immersionMeanCurvatureVector_eq_zero
      hE (.of_forall h.inner_eq_inner_mvfderiv) (h.meanCurvatureVector_eq_zero y)) hm hx

/-- For a positive-dimensional Euclidean minimal immersion, a continuous function on the compact
closure of a set of manifold-interior points is bounded below by its values on the frontier of that
set if it is `C²` and superharmonic on the set. -/
theorem ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0)
    {U : Set M} (hUc : IsCompact (closure U)) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x) (hwc : ContinuousOn w (closure U))
    (hΔ : ∀ x ∈ U, laplaceBeltrami I w x ≤ 0)
    {m : ℝ} (hm : ∀ x ∈ frontier U, m ≤ w x) {x : M} (hx : x ∈ closure U) : m ≤ w x :=
  have hφ : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖f y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp h.contMDiff
  TauCeti.Manifold.ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge hUc hUint hwc
    hφ.continuous.continuousOn hw (fun y _ ↦ hφ y) hΔ
    (fun y _ ↦ (h.contMDiff y).laplaceBeltrami_norm_sq_pos_of_immersionMeanCurvatureVector_eq_zero
      hE (.of_forall h.inner_eq_inner_mvfderiv) (h.meanCurvatureVector_eq_zero y)) hm hx

end TauCeti.IsMinimalImmersion
