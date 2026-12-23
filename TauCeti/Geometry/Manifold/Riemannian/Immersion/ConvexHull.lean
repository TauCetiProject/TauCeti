/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# The convex hull property of Euclidean minimal immersions

Let `K` be a compact subset of a positive-dimensional Riemannian manifold and `U ⊆ K` an open
set of manifold-interior points. A continuous map on `K` that is a `C²` minimal isometric
immersion on `U` has image in the convex hull of `f '' (K \ U)`. The coordinate functions
are harmonic on `U` and the squared norm is strictly subharmonic there. Applying the weak
maximum principle to the coordinates and then Hahn–Banach separation proves the inclusion.

This applies to a compact manifold with boundary by taking `U` to be its manifold interior.
For a compact subset of a boundaryless manifold one can take `U = interior K`. A nonempty
compact boundaryless manifold of positive dimension admits no Euclidean minimal immersion.

Adapted from [Giada Franz’s formalization in ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/ecd310dd9297efd7c5ee2a7ef06d60d3bbdaeda7/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/ConvexHull/Basic.lean

## References

* Giada Franz's formalization in `riccardobrasca/ColdingMinicozziTheory`,
  `ForTauCeti/Geometry/Manifold/Riemannian/Immersion/ConvexHull/Basic.lean`, revision
  `ecd310dd9297efd7c5ee2a7ef06d60d3bbdaeda7` (Apache 2.0).

* T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, Graduate Studies in
  Mathematics 121, AMS, 2011, §1.3.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : M → F}

section Compact

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A map from a positive-dimensional manifold, continuous on a compact set and `C²`,
minimal and isometric on an open subset of its manifold-interior points, has image in the
convex hull of the image of the remainder. -/
theorem _root_.ContinuousOn.image_subset_convexHull_sdiff_of_immersionMeanCurvatureVector_eq_zero
    {K U : Set M} (hfc : ContinuousOn f K) (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    (hUint : ∀ x ∈ U, I.IsInteriorPoint x) (hE : finrank ℝ E ≠ 0)
    (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℝ)
    (hmin : ∀ x ∈ U,
      immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0) :
    f '' K ⊆ convexHull ℝ (f '' (K \ U)) := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra hnot
  have hcpt := (hK.diff hU).image_of_continuousOn (hfc.mono sdiff_subset)
  obtain ⟨l, s, hl, hs⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    hcpt.convexHull.isClosed hnot
  set e := (InnerProductSpace.toDual ℝ F).symm l
  have hle (y : M) : l (f y) = ⟪f y, e⟫_ℝ := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hg' (y : M) (hy : y ∈ U) : ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace I z,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f z v, mvfderiv I f z w⟫_ℝ := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hg z hz
  have hbound : ⟪f x, e⟫_ℝ ≤ s := by
    refine le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_le hK hU hUK hUint
      (u := fun y ↦ ⟪f y, e⟫_ℝ) (w := fun y ↦ ‖f y‖ ^ 2) (hfc.inner continuousOn_const)
      (hfc.norm.pow 2) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
    · exact (contDiff_id.inner ℝ contDiff_const).contMDiff.contMDiffAt.comp y (hf y hy)
    · exact (contDiff_norm_sq ℝ).contMDiff.contMDiffAt.comp y (hf y hy)
    · exact ((immersionMeanCurvatureVector_eq_zero_iff_laplaceBeltrami_inner_eq_zero
        (hf y hy) (hg' y hy)).mp (hmin y hy) e).ge
    · rw [(hf y hy).laplaceBeltrami_norm_sq_eq_of_immersionMeanCurvatureVector_eq_zero
        (hg' y hy) (hmin y hy)]
      exact mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hE))
    · rw [← hle]
      exact (hl _ (subset_convexHull ℝ _ (mem_image_of_mem f hy))).le
  exact hs.not_ge (hle x ▸ hbound)

/-- The convex hull property for a compact subset of a positive-dimensional boundaryless
manifold. `C²` regularity, metric preservation and minimality are required in the interior, and
continuity on the compact set. -/
theorem
  _root_.ContinuousOn.image_subset_convexHull_sdiff_interior_of_immersionMeanCurvatureVector_eq_zero
    [BoundarylessManifold I M] {K : Set M} (hfc : ContinuousOn f K) (hK : IsCompact K)
    (hE : finrank ℝ E ≠ 0) (hf : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ x ∈ interior K, ∀ v w : TangentSpace I x,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℝ)
    (hmin : ∀ x ∈ interior K,
      immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0) :
    f '' K ⊆ convexHull ℝ (f '' (K \ interior K)) :=
  hfc.image_subset_convexHull_sdiff_of_immersionMeanCurvatureVector_eq_zero hK isOpen_interior
    interior_subset (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hE hf hg hmin

/-- For a positive-dimensional Euclidean minimal immersion, a continuous function on the compact
closure of an open set of manifold-interior points is bounded above by its frontier values if it
is `C²` and subharmonic on the open set. -/
theorem IsMinimalImmersion.le_of_laplaceBeltrami_nonneg_of_forall_mem_frontier_le
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : Module.finrank ℝ E ≠ 0)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x) (hwc : ContinuousOn w (closure U))
    (hΔ : ∀ x ∈ U, 0 ≤ laplaceBeltrami I w x)
    {m : ℝ} (hm : ∀ x ∈ frontier U, w x ≤ m) {x : M} (hx : x ∈ closure U) : w x ≤ m := by
  have hφ : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖f y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp h.contMDiff
  refine TauCeti.Manifold.le_of_laplaceBeltrami_nonneg_of_forall_mem_frontier_le hU hUc hUint
    hwc hφ.continuous.continuousOn hw (fun y _ ↦ hφ y) hΔ (fun y _ ↦ ?_) hm hx
  rw [(h.contMDiff y).laplaceBeltrami_norm_sq_eq_of_immersionMeanCurvatureVector_eq_zero
    (.of_forall h.inner_mvfderiv) (h.meanCurvatureVector_eq_zero y)]
  exact mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hE))

/-- For a positive-dimensional Euclidean minimal immersion, a continuous function on the compact
closure of an open set of manifold-interior points is bounded below by its frontier values if it
is `C²` and superharmonic on the open set. -/
theorem IsMinimalImmersion.ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : Module.finrank ℝ E ≠ 0)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x) (hwc : ContinuousOn w (closure U))
    (hΔ : ∀ x ∈ U, laplaceBeltrami I w x ≤ 0)
    {m : ℝ} (hm : ∀ x ∈ frontier U, m ≤ w x) {x : M} (hx : x ∈ closure U) : m ≤ w x := by
  have hφ : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖f y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp h.contMDiff
  refine TauCeti.Manifold.ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge hU hUc hUint
    hwc hφ.continuous.continuousOn hw (fun y _ ↦ hφ y) hΔ (fun y _ ↦ ?_) hm hx
  rw [(h.contMDiff y).laplaceBeltrami_norm_sq_eq_of_immersionMeanCurvatureVector_eq_zero
    (.of_forall h.inner_mvfderiv) (h.meanCurvatureVector_eq_zero y)]
  exact mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hE))

end Compact

/-- The image of a compact subset of a positive-dimensional Euclidean minimal immersion in a
boundaryless manifold lies in the convex hull of the image of its frontier. -/
theorem IsMinimalImmersion.image_subset_convexHull_frontier [BoundarylessManifold I M]
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0)
    {K : Set M} (hK : IsCompact K) : f '' K ⊆ convexHull ℝ (f '' frontier K) := by
  have hf : ContMDiff I 𝓘(ℝ, F) ((1 : ℕ∞ω) + 1) f := by
    simpa only [one_add_one_eq_two] using h.contMDiff
  have := hf.isContMDiffRiemannianBundle_of_inner_mfderiv h.inner_mfderiv
  have hfc : ContinuousOn f K := h.contMDiff.continuous.continuousOn
  refine (hfc.image_subset_convexHull_sdiff_interior_of_immersionMeanCurvatureVector_eq_zero hK hE
      (fun y _ ↦ h.contMDiff y) (fun y _ ↦ h.inner_mvfderiv y)
      fun y _ ↦ h.meanCurvatureVector_eq_zero y).trans ?_
  exact convexHull_mono (image_mono (sdiff_subset_sdiff_left subset_closure))

/-- On a compact manifold, the image of a positive-dimensional Euclidean minimal immersion lies
in the convex hull of the image of the manifold boundary. -/
theorem IsMinimalImmersion.range_subset_convexHull_boundary [CompactSpace M]
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0) :
    range f ⊆ convexHull ℝ (f '' I.boundary M) := by
  have hf : ContMDiff I 𝓘(ℝ, F) ((1 : ℕ∞ω) + 1) f := by
    simpa only [one_add_one_eq_two] using h.contMDiff
  have := hf.isContMDiffRiemannianBundle_of_inner_mfderiv h.inner_mfderiv
  have hfc : ContinuousOn f univ := h.contMDiff.continuous.continuousOn
  simpa only [image_univ, ← compl_eq_univ_sdiff, I.compl_interior] using
    hfc.image_subset_convexHull_sdiff_of_immersionMeanCurvatureVector_eq_zero isCompact_univ
      (I.isOpen_interior two_ne_zero) (subset_univ _) (fun _ hy ↦ hy) hE
      (fun y _ ↦ h.contMDiff y) (fun y _ ↦ h.inner_mvfderiv y)
      (fun y _ ↦ h.meanCurvatureVector_eq_zero y)

/-- A nonempty compact boundaryless manifold of positive dimension admits no minimal immersion
into a Euclidean space. -/
theorem not_isMinimalImmersion_model_space [BoundarylessManifold I M] [CompactSpace M] [Nonempty M]
    (hE : finrank ℝ E ≠ 0) : ¬IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f := by
  intro h
  have := h.image_subset_convexHull_frontier hE isCompact_univ
  rw [frontier_univ, image_empty, convexHull_empty, subset_empty_iff, image_eq_empty] at this
  exact univ_nonempty.ne_empty this

end TauCeti
