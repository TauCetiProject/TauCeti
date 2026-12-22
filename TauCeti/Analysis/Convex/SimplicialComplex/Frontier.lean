/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Normed.Affine.Frontier

/-!
# The frontier of a finite geometric simplicial complex

A face of a finite geometric simplicial complex whose relative interior meets the frontier
of the underlying space lies entirely in that frontier. If the underlying space is the closure
of its ambient interior, the frontier is covered by the faces of ambient codimension one.
This applies in particular to finite conforming triangulations by full-dimensional simplices.

The arguments use the open-simplex carrier
`Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior` and the density of frontier
points outside affine sets of codimension at least two
(`TauCeti.frontier_subset_closure_sdiff_iUnion_of_finrank`).

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer,
  1972, Chapter 2, for the open simplices of a geometric simplicial complex.
-/

public section

open Set Filter Topology Module

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {s t : Finset E} {x : E}

/-- If the relative interior of a face of a finite complex meets the ambient interior of the
underlying space, its entire relative interior lies in the ambient interior. -/
theorem intrinsicInterior_subset_interior_space (hK : K.faces.Finite) (hs : s ∈ K.faces)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) (hi : x ∈ interior K.space) :
    intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ interior K.space := by
  intro y hy
  obtain ⟨z, hz, a, b, ha, hb, hab, he⟩ :=
    TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hy
      (TauCeti.intrinsicInterior_subset_affineSpan hx)
  -- Near x only faces containing x can occur.
  have hnear : ∀ᶠ q in 𝓝 x, ∀ t ∈ K.faces,
      q ∈ convexHull ℝ (t : Set E) → x ∈ convexHull ℝ (t : Set E) :=
    hK.eventually_all.mpr fun t _ ↦ by
      by_cases ht : x ∈ convexHull ℝ (t : Set E)
      · exact Eventually.of_forall fun _ _ ↦ ht
      · have hevent : ∀ᶠ q in 𝓝 x, q ∉ convexHull ℝ (t : Set E) :=
          (t.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds ht
        exact hevent.mono fun _ hq h ↦ (hq h).elim
  have hinside : ∀ᶠ q in 𝓝 x, q ∈ K.space := mem_interior_iff_mem_nhds.mp hi
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp (hinside.and hnear)
  -- Contract the neighbourhood towards z in the same face.
  have hopen : IsOpenMap (fun q : E ↦ a • q + b • z) :=
    (isOpenMap_add_right (b • z)).comp (isOpenMap_smul₀ ha.ne')
  refine interior_maximal ?_ (hopen U hUopen) ⟨x, hxU, he⟩
  rintro _ ⟨q, hq, rfl⟩
  have hq' := hU hq
  obtain ⟨t, ht, hqt⟩ := mem_space_iff.mp hq'.1
  have hst := subset_of_mem_intrinsicInterior_of_mem_convexHull hs ht hx (hq'.2 t ht hqt)
  exact convexHull_subset_space ht ((convex_convexHull ℝ _)
    hqt (convexHull_mono (Finset.coe_subset.mpr hst) hz) ha.le hb.le hab)

/-- If a point in the relative interior of a face of a finite geometric complex is on the
frontier of the complex's underlying space, then the whole closed face is on the frontier. -/
theorem convexHull_subset_frontier_space_of_mem_intrinsicInterior
    (hK : K.faces.Finite) (hs : s ∈ K.faces)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) (hxf : x ∈ frontier K.space) :
    convexHull ℝ (s : Set E) ⊆ frontier K.space := by
  have hrel : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ frontier K.space := by
    intro y hy
    rw [← closure_sdiff_interior]
    refine ⟨subset_closure (convexHull_subset_space hs (intrinsicInterior_subset hy)), ?_⟩
    exact fun h ↦ disjoint_left.mp disjoint_interior_frontier
      (intrinsicInterior_subset_interior_space hK hs hy h hx) hxf
  intro y hy
  have hseg := (convex_convexHull ℝ (s : Set E))
    |>.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure hy)
  exact isClosed_frontier.closure_subset_iff.mpr (hseg.trans hrel)
    (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

variable [FiniteDimensional ℝ E]

/-- A point in the relative interior of a face with ambient codimension zero is an interior
point of the underlying space. -/
theorem mem_interior_space_of_card_eq (hs : s ∈ K.faces)
    (hc : s.card = finrank ℝ E + 1)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    x ∈ interior K.space := by
  have hspan : affineSpan ℝ (convexHull ℝ (s : Set E)) = ⊤ := by
    rw [affineSpan_convexHull, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype,
      AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one (K.indep hs)]
    simpa using hc
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan] at hx
  exact mem_interior_iff_mem_nhds.mpr
    (hx.2.mono fun y hy ↦ convexHull_subset_space hs (hy (by simp)))

/-- For a finite geometric complex whose underlying space is the closure of its interior,
every point of the frontier belongs to a closed face of ambient codimension one that is
entirely contained in the frontier. -/
theorem mem_frontier_space_iff (hK : K.faces.Finite)
    (hreg : closure (interior K.space) = K.space) :
    x ∈ frontier K.space ↔ ∃ s ∈ K.faces, s.card = finrank ℝ E ∧
      x ∈ convexHull ℝ (s : Set E) ∧ convexHull ℝ (s : Set E) ⊆ frontier K.space := by
  classical
  let : Finite K.faces := hK.to_subtype
  let J := {s : K.faces // s.val.card < finrank ℝ E}
  let A : J → AffineSubspace ℝ E := fun s ↦ affineSpan ℝ (s.val.val : Set E)
  have hA (s : J) : finrank ℝ (A s).direction + 1 < finrank ℝ E :=
    (finrank_direction_affineSpan_add_one s.val.property).trans_lt s.property
  let B := ⋃ s : {s : K.faces // s.val.card = finrank ℝ E ∧
      convexHull ℝ (s.val : Set E) ⊆ frontier K.space}, convexHull ℝ (s.val.val : Set E)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun s ↦
    s.val.val.finite_toSet.isClosed_convexHull ℝ
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, _, hxs, hsub⟩ ↦ hsub hxs⟩
  have hcl : IsClosed K.space := hreg ▸ isClosed_closure
  have hsub : frontier K.space \ ⋃ j, (A j : Set E) ⊆ B := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := (existsUnique_mem_intrinsicInterior (hcl.frontier_subset hw.1)).exists
    have hle : s.card ≤ finrank ℝ E + 1 := by
      rw [← finrank_direction_affineSpan_add_one hs]
      exact Nat.add_le_add_right (Submodule.finrank_le _) _
    have hne : s.card ≠ finrank ℝ E + 1 :=
      fun h ↦ disjoint_left.mp disjoint_interior_frontier
        (mem_interior_space_of_card_eq hs h hws) hw.1
    have hge : finrank ℝ E ≤ s.card := by
      by_contra! h
      exact hw.2 (mem_iUnion.mpr ⟨⟨⟨s, hs⟩, h⟩,
        convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hws)⟩)
    have hcard : s.card = finrank ℝ E := by omega
    exact mem_iUnion.mpr ⟨⟨⟨s, hs⟩, hcard,
      convexHull_subset_frontier_space_of_mem_intrinsicInterior hK hs hws hw.1⟩,
      intrinsicInterior_subset hws⟩
  have hxB := hB.closure_subset_iff.mpr hsub
    (TauCeti.frontier_subset_closure_sdiff_iUnion_of_finrank hreg A hA hx)
  obtain ⟨s, hs⟩ := mem_iUnion.mp hxB
  exact ⟨s.val, s.val.property, s.property.1, hs, s.property.2⟩

end Geometry.SimplicialComplex
