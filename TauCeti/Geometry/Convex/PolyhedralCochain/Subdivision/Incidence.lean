/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Boundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Subdivision.Basic
import TauCeti.Analysis.Convex.Exposed.Separation

/-!
# Signed facet incidences in subdivisions

In a finite polyhedral complex, two distinct coplanar cells with the same orientation
induce opposite signs on a common facet. At a facet inside the subdivided support, there
is exactly one other incident subdivision piece, with the opposite sign.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/{Incidence,InternalFacet}.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Module

noncomputable section

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}

/-- A common geometric facet of two distinct, equally oriented cells of a
complex has opposite signed orientations in their boundary families. -/
theorem eq_reverse_of_mem_boundaryFacets (C : FinitePolyhedralComplex h)
    {σ τ : OrientedCell h k} (hσ : σ.carrier ∈ C.cells) (hτ : τ.carrier ∈ C.cells)
    (hne : σ.carrier ≠ τ.carrier)
    (hspan : affineSpan ℝ σ.carrier = affineSpan ℝ τ.carrier)
    (ho : σ.orientation = τ.orientation)
    {υ ω : OrientedCell h (k + 1)} (hυ : υ ∈ σ.boundaryFacets)
    (hω : ω ∈ τ.boundaryFacets) (hc : υ.carrier = ω.carrier) : υ = ω.reverse := by
  obtain ⟨F, hF, hFne, hFdim, rfl⟩ := (σ.mem_boundaryFacets υ).mp hυ
  obtain ⟨G, hG, hGne, hGdim, rfl⟩ := (τ.mem_boundaryFacets ω).mp hω
  simp only [OrientedCell.boundaryFacet_carrier] at hc
  subst G
  have := h.finiteDimensional
  have hdisj : Disjoint (intrinsicInterior ℝ σ.carrier) τ.carrier := by
    refine Set.disjoint_left.mpr fun x hxσ hxτ => hne ?_
    exact C.eq_of_subset_of_finrank_direction_le hσ hτ
      (C.subset_of_mem_intrinsicInterior hσ hτ hxσ hxτ) (by rw [hspan])
  obtain ⟨l, hl, hm⟩ := hF.exists_opposite_exposing hG σ.rational.convex τ.rational.convex
    hFne hFdim hspan hdisj
  exact σ.boundaryFacet_eq_reverse_of_toExposed τ hF hG hFne hFdim ho l hl hm

/-- A signed facet belongs to at most one equally oriented cell of a complex
in a fixed affine span. A second parent would induce the opposite sign. -/
theorem eq_of_common_boundaryFacet (C : FinitePolyhedralComplex h)
    {σ τ : OrientedCell h k} (hσ : σ.carrier ∈ C.cells) (hτ : τ.carrier ∈ C.cells)
    (hspan : affineSpan ℝ σ.carrier = affineSpan ℝ τ.carrier)
    (ho : σ.orientation = τ.orientation)
    {υ : OrientedCell h (k + 1)} (hυσ : υ ∈ σ.boundaryFacets)
    (hυτ : υ ∈ τ.boundaryFacets) : σ = τ := by
  by_cases hc : σ.carrier = τ.carrier
  · exact OrientedCell.ext hc ho
  · exact (υ.reverse_ne_self
      (C.eq_reverse_of_mem_boundaryFacets hσ hτ hc hspan ho hυσ hυτ rfl).symm).elim

/-- A geometric facet contained in a distinct equally oriented cell of the same
affine span occurs there with the opposite boundary orientation. -/
theorem reverse_mem_boundaryFacets_of_subset (C : FinitePolyhedralComplex h)
    {σ τ : OrientedCell h k} (hσ : σ.carrier ∈ C.cells) (hτ : τ.carrier ∈ C.cells)
    (hne : σ.carrier ≠ τ.carrier)
    (hspan : affineSpan ℝ σ.carrier = affineSpan ℝ τ.carrier)
    (ho : σ.orientation = τ.orientation)
    {υ : OrientedCell h (k + 1)} (hυ : υ ∈ σ.boundaryFacets)
    (hsub : υ.carrier ⊆ τ.carrier) : υ.reverse ∈ τ.boundaryFacets := by
  have := h.finiteDimensional
  obtain ⟨F, hF, hFne, hFdim, rfl⟩ := (σ.mem_boundaryFacets υ).mp hυ
  rw [OrientedCell.boundaryFacet_carrier] at hsub
  have hFC := C.face_closed σ.carrier hσ F ⟨hFne, hF⟩
  have hG := (C.isPolyhedralFace_of_subset hFC hτ hsub).isExposed
  have hdim : finrank ℝ (vectorSpan ℝ F) + 1 =
      finrank ℝ (vectorSpan ℝ τ.carrier) := by
    rw [← direction_affineSpan ℝ τ.carrier, ← hspan, direction_affineSpan]
    exact hFdim
  have he := C.eq_reverse_of_mem_boundaryFacets hσ hτ hne hspan ho
    (σ.boundaryFacet_mem_boundaryFacets hF hFne hFdim)
    (τ.boundaryFacet_mem_boundaryFacets hG hFne hdim) (by simp)
  rw [he, OrientedCell.reverse_reverse]
  exact τ.boundaryFacet_mem_boundaryFacets hG hFne hdim

end TauCeti.FinitePolyhedralComplex

open Filter Topology

namespace TauCeti.OrientedCell.IsOrientedSubdivision

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  {σ τ : OrientedCell h k} {Q : Finset (OrientedCell h k)}
  {C : FinitePolyhedralComplex h} {υ : OrientedCell h (k + 1)}

/-- Close to a relative interior point of an internal facet, an outward ray
lies in another subdivision piece containing the entire facet. -/
private theorem exists_other_piece_of_mem_intrinsicInterior
    (hQ : IsOrientedSubdivision σ Q) (hQC : ∀ η ∈ Q, η.carrier ∈ C.cells)
    (hτ : τ ∈ Q) (hυ : υ ∈ τ.boundaryFacets)
    (hmeet : (intrinsicInterior ℝ υ.carrier ∩ intrinsicInterior ℝ σ.carrier).Nonempty) :
    ∃ η ∈ Q, η ≠ τ ∧ υ.carrier ⊆ η.carrier := by
  obtain ⟨q, hqυ, hqσ⟩ := hmeet
  obtain ⟨F, hF, hFn, hFd, hυF⟩ := (τ.mem_boundaryFacets υ).mp hυ
  have hFc : υ.carrier = F := by rw [hυF, boundaryFacet_carrier]
  have hproper : F ≠ τ.carrier := by intro he; rw [he] at hFd; omega
  obtain ⟨y, hy, hyF⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hF.subset hproper)
  obtain ⟨l, hl⟩ : ∃ l : V →L[ℝ] ℝ, F = l.toExposed τ.carrier := hF hFn
  have hqmax : q ∈ l.toExposed τ.carrier := hl ▸ hFc ▸ intrinsicInterior_subset hqυ
  have hylt := l.apply_lt_of_notMem_toExposed hy (hl ▸ hyF) hqmax
  let f : ℝ → V := fun t => q + t • (q - y)
  have hf : Tendsto f (𝓝 0) (𝓝 q) := by
    have hc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [f, zero_smul, add_zero] using hc.tendsto 0
  have hfspan (t : ℝ) : f t ∈ affineSpan ℝ σ.carrier := by
    have hqA := subset_affineSpan ℝ σ.carrier (intrinsicInterior_subset hqσ)
    have hyA := subset_affineSpan ℝ σ.carrier (hQ.carrier_subset hτ hy)
    simpa only [f, vadd_eq_add, vsub_eq_sub, add_comm] using
      (affineSpan ℝ σ.carrier).vadd_mem_of_mem_direction
        ((affineSpan ℝ σ.carrier).direction.smul_mem t
          ((affineSpan ℝ σ.carrier).vsub_mem_direction hqA hyA)) hqA
  have hnear : σ.carrier ∈ 𝓝[affineSpan ℝ σ.carrier] q := by
    obtain ⟨q', hq', rfl⟩ := hqσ
    rw [nhdsWithin_eq_map_subtypeVal q'.property]
    exact mem_interior_iff_mem_nhds.mp hq'
  have hfσ : ∀ᶠ t in 𝓝 0, f t ∈ σ.carrier :=
    (tendsto_nhdsWithin_iff.mpr ⟨hf, Eventually.of_forall hfspan⟩).eventually hnear
  have hυC : υ.carrier ∈ C.cells := hFc ▸ C.face_closed τ.carrier (hQC τ hτ) F ⟨hFn, hF⟩
  have hinc := hf.eventually (C.eventually_subset_of_mem_intrinsicInterior hυC hqυ)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htσ, htinc⟩ :=
    (hpos.and ((hfσ.and hinc).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨η, hη, hftη⟩ := Set.mem_iUnion₂.mp (hQ.biUnion_carrier ▸ htσ)
  refine ⟨η, hη, ?_, htinc η.carrier (hQC η hη) hftη⟩
  rintro rfl
  have hle := hqmax.2 (f t) hftη
  simp only [f, map_add, map_smul, map_sub, smul_eq_mul] at hle
  linarith [mul_pos ht (sub_pos.mpr hylt)]

/-- A facet meeting the relative interior of the subdivided cell in its own
relative interior has exactly one other incident piece, with the opposite sign. -/
theorem existsUnique_reverse_mem_boundaryFacets
    (hQ : IsOrientedSubdivision σ Q)
    (hQC : ∀ η ∈ Q, η.carrier ∈ C.cells) (hτ : τ ∈ Q)
    (hυ : υ ∈ τ.boundaryFacets)
    (hmeet : (intrinsicInterior ℝ υ.carrier ∩ intrinsicInterior ℝ σ.carrier).Nonempty) :
    ∃! η : OrientedCell h k, η ∈ Q ∧ η ≠ τ ∧ υ.reverse ∈ η.boundaryFacets := by
  obtain ⟨η, hη, hne, hsub⟩ := hQ.exists_other_piece_of_mem_intrinsicInterior hQC hτ hυ hmeet
  have hcarne : τ.carrier ≠ η.carrier := fun he =>
    hne (OrientedCell.ext he.symm ((hQ.orientation_eq η hη).trans (hQ.orientation_eq τ hτ).symm))
  have hrev := C.reverse_mem_boundaryFacets_of_subset (hQC τ hτ) (hQC η hη) hcarne
    ((hQ.affineSpan_eq hτ).trans (hQ.affineSpan_eq hη).symm)
    ((hQ.orientation_eq τ hτ).trans (hQ.orientation_eq η hη).symm) hυ hsub
  refine ⟨η, ⟨hη, hne, hrev⟩, ?_⟩
  rintro ξ ⟨hξ, _, hυξ⟩
  exact C.eq_of_common_boundaryFacet (hQC ξ hξ) (hQC η hη)
    ((hQ.affineSpan_eq hξ).trans (hQ.affineSpan_eq hη).symm)
    ((hQ.orientation_eq ξ hξ).trans (hQ.orientation_eq η hη).symm) hυξ hrev

/-- Every boundary facet of a subdivision piece is supported on the coarse
relative boundary or has exactly one other incident piece with the opposite
signed orientation. -/
theorem carrier_subset_intrinsicFrontier_or_existsUnique_reverse_mem_boundaryFacets
    (hQ : IsOrientedSubdivision σ Q)
    (hQC : ∀ η ∈ Q, η.carrier ∈ C.cells) (hτ : τ ∈ Q)
    (hυ : υ ∈ τ.boundaryFacets) :
    υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier ∨
      ∃! η : OrientedCell h k, η ∈ Q ∧ η ≠ τ ∧ υ.reverse ∈ η.boundaryFacets := by
  have := h.finiteDimensional
  by_cases hb : υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier
  · exact Or.inl hb
  right
  obtain ⟨y, hy, hyb⟩ := Set.not_subset.mp hb
  have hsub : υ.carrier ⊆ σ.carrier := by
    obtain ⟨F, hF, _, _, rfl⟩ := (τ.mem_boundaryFacets υ).mp hυ
    rw [boundaryFacet_carrier]
    exact hF.subset.trans (hQ.carrier_subset hτ)
  have hyσ : y ∈ intrinsicInterior ℝ σ.carrier := by
    rw [← intrinsicClosure_sdiff_intrinsicFrontier]
    exact ⟨subset_intrinsicClosure (hsub hy), hyb⟩
  have hconvυ := υ.rational.convex
  obtain ⟨z, hz⟩ := υ.nonempty.intrinsicInterior hconvυ
  apply hQ.existsUnique_reverse_mem_boundaryFacets hQC hτ hυ
  refine ⟨midpoint ℝ z y, ?_, ?_⟩
  · exact hconvυ.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hz (subset_intrinsicClosure hy) (midpoint_mem_openSegment z y)
  · rw [midpoint_comm]
    exact σ.rational.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hyσ (subset_intrinsicClosure (hsub (intrinsicInterior_subset hz)))
      (midpoint_mem_openSegment y z)

end TauCeti.OrientedCell.IsOrientedSubdivision
