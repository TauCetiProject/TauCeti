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
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# The convex hull property of Euclidean minimal immersions

Let `K` be a compact subset of a positive-dimensional Riemannian manifold and `U ⊆ K` an open
set of manifold-interior points. A continuous map on `K` that is a `C²` minimal isometric
immersion on `U` has image in the convex hull of `f '' (K \ U)`. The linear coordinates of `f`
are harmonic on `U` and the squared norm is strictly subharmonic there, so `⟪f, e⟫ + ε ‖f‖²` has
no local maximum in `U` for `ε > 0`. Letting `ε → 0` bounds each linear coordinate on `K` by its
bound on `K \ U`, and Hahn–Banach separation proves the inclusion. No regularity of the source
metric is assumed: on `U` it follows from that of `f`, and the Laplacian is taken on the open
submanifold `U`.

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
open scoped InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : M → F}

/-- Let `f` be a `C²` isometric immersion with zero mean curvature on an open set `U`, in positive
dimension. Then no function `⟪f, e⟫ + ε ‖f‖²` with `ε > 0` has a local maximum at a
manifold-interior point of `U`. The source metric is not assumed to be `C¹`: this holds on `U` by
`IsMinimalImmersion.isContMDiffRiemannianBundle`, so the Laplacian is taken on the open submanifold
`U`. -/
private theorem not_isLocalMax_inner_add_mul_norm_sq {U : TopologicalSpace.Opens M}
    (hE : finrank ℝ E ≠ 0) (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℝ)
    (hmin : ∀ x ∈ U,
      immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0)
    {x : M} (hx : x ∈ U) (hxI : I.IsInteriorPoint x) (e : F) {ε : ℝ} (hε : 0 < ε) :
    ¬IsLocalMax (fun y ↦ ⟪f y, e⟫_ℝ + ε * ‖f y‖ ^ 2) x := by
  intro hmax
  let x' : U := ⟨x, hx⟩
  let φ : U → F := f ∘ Subtype.val
  have hφ : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) φ := by
    refine ⟨isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, F),
      fun y ↦ (hf y y.property).comp y contMDiff_subtypeVal.contMDiffAt, fun y v w ↦ ?_,
      fun y ↦ (immersionMeanCurvatureVector_comp_subtypeVal U y).trans (hmin y y.property)⟩
    have hfd : MDifferentiableAt I 𝓘(ℝ, F) f y := (hf y y.property).mdifferentiableAt two_ne_zero
    have hι : MDifferentiableAt I I (Subtype.val : U → M) y :=
      (contMDiff_subtypeVal (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero
    rw [inner_mfderiv_eq_inner_mvfderiv, mvfderiv_comp_apply y hfd hι,
      mvfderiv_comp_apply y hfd hι, ← hg y y.property]
    exact (IsLocalRiemannianIsometry.subtype_val (I := I) U).inner_mfderiv y v w
  have := hφ.isContMDiffRiemannianBundle
  have hmax' : IsLocalMax ((fun y ↦ ⟪f y, e⟫_ℝ + ε * ‖f y‖ ^ 2) ∘ (Subtype.val : U → M)) x' :=
    IsLocalMax.comp_continuous (b := x') hmax continuous_subtypeVal.continuousAt
  have hΔ := laplaceBeltrami_add_mul_nonpos_of_isLocalMax (I := I) (x := x')
    (f := fun y ↦ ⟪φ y, e⟫_ℝ) (g := fun y ↦ ‖φ y‖ ^ 2) (k := ε)
    ((contDiff_id.inner ℝ contDiff_const).contMDiff.contMDiffAt.comp x' (hφ.contMDiff x'))
    ((contDiff_norm_sq ℝ).contMDiff.contMDiffAt.comp x' (hφ.contMDiff x'))
    (I.isInteriorPoint_iff_isInteriorPoint_val.2 hxI) hmax'
  rw [(isMinimalImmersion_iff_forall_laplaceBeltrami_inner_eq_zero hφ.contMDiff
    hφ.inner_eq_inner_mvfderiv).1 hφ e, Pi.zero_apply, zero_add] at hΔ
  have hpos := (hφ.contMDiff x').laplaceBeltrami_norm_sq_pos_of_immersionMeanCurvatureVector_eq_zero
    hE (.of_forall hφ.inner_eq_inner_mvfderiv) (hφ.meanCurvatureVector_eq_zero x')
  exact hΔ.not_gt (mul_pos hε hpos)

/-- **Convex hull property on a compact set.** Let `K` be a compact subset of a manifold of positive
dimension and `U ⊆ K` an open set of manifold-interior points. If a map `f` into a Euclidean space
is continuous on `K`, and `C²`, isometric and with zero mean curvature vector on `U`, then `f '' K`
lies in the convex hull of `f '' (K \ U)`. -/
theorem
    _root_.ContinuousOn.image_subset_convexHull_image_sdiff_of_immersionMeanCurvatureVector_eq_zero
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
  have hw : ContinuousOn (fun y ↦ ‖f y‖ ^ 2) K := hfc.norm.pow 2
  -- A maximum over `K` of `⟪f, e⟫ + ε ‖f‖²` lies in `K \ U`, where `⟪f, e⟫ ≤ s`; then let `ε → 0`.
  have hbound : ⟪f x, e⟫_ℝ ≤ s := by
    refine (hK.bddAbove_image hw).le_of_forall_pos_exists_add_mul_le
      (f := fun y ↦ ⟪f y, e⟫_ℝ) fun ε hε ↦ ?_
    obtain ⟨z, hzK, hz⟩ := hK.exists_isMaxOn ⟨x, hx⟩
      ((hfc.inner continuousOn_const).add (continuousOn_const.mul hw) :
        ContinuousOn (fun y ↦ ⟪f y, e⟫_ℝ + ε * ‖f y‖ ^ 2) K)
    have hzU : z ∉ U := fun hzU ↦ not_isLocalMax_inner_add_mul_norm_sq (U := ⟨U, hU⟩) hE hf hg
      hmin hzU (hUint z hzU) e hε (hz.isLocalMax (mem_of_superset (hU.mem_nhds hzU) hUK))
    refine ⟨z, hzK, isMaxOn_iff.1 hz x hx, ?_⟩
    rw [← hle]
    exact (hl _ (subset_convexHull ℝ _ (mem_image_of_mem f ⟨hzK, hzU⟩))).le
  exact hs.not_ge (hle x ▸ hbound)

/-- The image of a compact subset of a positive-dimensional Euclidean minimal immersion in a
boundaryless manifold lies in the convex hull of the image of its frontier. -/
theorem IsMinimalImmersion.image_subset_convexHull_image_frontier [BoundarylessManifold I M]
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0)
    {K : Set M} (hK : IsCompact K) : f '' K ⊆ convexHull ℝ (f '' frontier K) := by
  have hfc : ContinuousOn f K := h.contMDiff.continuous.continuousOn
  refine (hfc.image_subset_convexHull_image_sdiff_of_immersionMeanCurvatureVector_eq_zero hK
      isOpen_interior interior_subset (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hE
      (fun y _ ↦ h.contMDiff y) (fun y _ ↦ h.inner_eq_inner_mvfderiv y)
      fun y _ ↦ h.meanCurvatureVector_eq_zero y).trans ?_
  exact convexHull_mono (image_mono (sdiff_subset_sdiff_left subset_closure))

/-- On a compact manifold, the image of a positive-dimensional Euclidean minimal immersion lies
in the convex hull of the image of the manifold boundary. -/
theorem IsMinimalImmersion.range_subset_convexHull_image_boundary [CompactSpace M]
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0) :
    range f ⊆ convexHull ℝ (f '' I.boundary M) := by
  have hfc : ContinuousOn f univ := h.contMDiff.continuous.continuousOn
  simpa only [image_univ, ← compl_eq_univ_sdiff, I.compl_interior] using
    hfc.image_subset_convexHull_image_sdiff_of_immersionMeanCurvatureVector_eq_zero isCompact_univ
      (I.isOpen_interior two_ne_zero) (subset_univ _) (fun _ hy ↦ hy) hE
      (fun y _ ↦ h.contMDiff y) (fun y _ ↦ h.inner_eq_inner_mvfderiv y)
      (fun y _ ↦ h.meanCurvatureVector_eq_zero y)

/-- A nonempty compact boundaryless manifold of positive dimension admits no minimal immersion
into a Euclidean space. -/
theorem not_isMinimalImmersion_model_space_of_compactSpace [BoundarylessManifold I M]
    [CompactSpace M] [Nonempty M] (hE : finrank ℝ E ≠ 0) :
    ¬IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f := by
  intro h
  have := h.image_subset_convexHull_image_frontier hE isCompact_univ
  rw [frontier_univ, image_empty, convexHull_empty, subset_empty_iff, image_eq_empty] at this
  exact univ_nonempty.ne_empty this

end TauCeti
