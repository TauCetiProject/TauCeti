/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Tessellation.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# The faces of a face-to-face tessellation as intersections of cells

In a face-to-face tessellation the faces are the nonempty intersections of finitely many cells: the
intersection of a nonempty finite set of cells is an exposed subset of each of them, and every face
is the intersection of the cells that contain it. In particular the faces are determined by the
incidence of points and cells.

For the second statement let `F` be a face of the cell `K` and `x` a point of the relative interior
of `F`. A cell that contains `x` contains `F`, since it meets `K` in an extreme subset. Suppose that
`y ∉ F` lies in every cell that contains `F`. The points `z` just beyond `x` on the line from `y`
through `x` lie in cells `L` that contain `x`, by local finiteness, hence `F` and `y`. As `x` lies
between `y` and `z`, and `L ∩ K` is extreme in `L`, the point `z` lies in `K`. As `F` is extreme in
`K`, the point `y` lies in `F`, a contradiction.

## Main results

* `TauCeti.IsFaceToFace.mem_tessFaces_of_eq_biInter`: a nonempty intersection of finitely many cells
  is a face.
* `TauCeti.IsTessellation.biInter_cells_eq`: a face is the intersection of the cells containing it.
* `TauCeti.IsTessellation.mem_tessFaces_iff_exists_finset`: the `k`-faces are the nonempty
  intersections of finitely many cells whose affine hull has dimension `k`.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Lemma 10.1.2, p. 448.
-/

public section

open Filter Module Set TopologicalSpace Topology

namespace TauCeti

/-- A nonempty compact set which is the intersection of a nonempty finite set of cells of a
face-to-face set of cells is a face, of the dimension of its affine hull. -/
theorem IsFaceToFace.mem_tessFaces_of_eq_biInter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {T : Set (NonemptyCompacts E)} (hT : IsFaceToFace T)
    {s : Finset (NonemptyCompacts E)} (hs : s.Nonempty) (hsT : ∀ K ∈ s, K ∈ T)
    {F : NonemptyCompacts E} (hF : (F : Set E) = ⋂ K ∈ s, (K : Set E)) :
    F ∈ tessFaces (finrank ℝ (vectorSpan ℝ (F : Set E))) T := by
  classical
  obtain ⟨K, hK⟩ := hs
  refine mem_tessFaces.2 ⟨K, hsT K hK, mem_faces.2 ⟨?_, rfl⟩⟩
  have h : (F : Set E) = ⋂₀ (s.image fun L : NonemptyCompacts E ↦ (K : Set E) ∩ L : Finset _) := by
    ext x
    simp only [hF, mem_iInter, Finset.coe_image, sInter_image, Finset.mem_coe, mem_inter_iff]
    exact ⟨fun hx L hL ↦ ⟨hx K hK, hx L hL⟩, fun hx L hL ↦ (hx L hL).2⟩
  rw [h]
  refine IsExposed.sInter ⟨_, Finset.mem_image_of_mem _ hK⟩ fun B hB ↦ ?_
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hB
  exact hT.isExposed_inter (hsT K hK) (hsT L hL)

namespace IsTessellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set (NonemptyCompacts E)}
  {F : NonemptyCompacts E} {k : ℕ}

/-- **A face is the intersection of the cells containing it**, in a face-to-face tessellation. -/
theorem biInter_cells_eq (hT : IsTessellation T) (hT' : IsFaceToFace T) (hF : F ∈ tessFaces k T) :
    ⋂ K ∈ {K ∈ T | (F : Set E) ⊆ K}, (K : Set E) = F := by
  have := hT.finiteDimensional
  obtain ⟨K, hK, hFK⟩ := mem_tessFaces.1 hF
  have hex := (mem_faces.1 hFK).1
  obtain ⟨x, hx⟩ := F.nonempty.intrinsicInterior (hex.convex (hT.convex K hK))
  have hxF := intrinsicInterior_subset hx
  -- A cell that contains `x` contains `F`.
  have hcell (L) (hL : L ∈ T) (hxL : x ∈ (L : Set E)) : (F : Set E) ⊆ L := fun y hy ↦ by
    obtain ⟨z, hz, hxz⟩ := exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx
      (subset_affineSpan ℝ _ hy)
    exact ((hT'.isExposed_inter hK hL).isExtreme.left_mem_of_mem_openSegment (hex.subset hy)
      (hex.subset hz) ⟨hex.subset hxF, hxL⟩ hxz).2
  refine Subset.antisymm (fun y hy ↦ ?_) (subset_iInter₂ fun L hL ↦ hL.2)
  have hy' (L) (hL : L ∈ T) (hFL : (F : Set E) ⊆ L) : y ∈ (L : Set E) :=
    mem_iInter₂.1 hy L ⟨hL, hFL⟩
  -- A point just beyond `x` on the line from `y` lies in a cell `L` that contains `x`.
  have hp : Tendsto (fun t : ℝ ↦ x + t • (x - y)) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun t : ℝ ↦ x + t • (x - y) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hsub, ht⟩ := ((hp.eventually (hT.locallyFinite.eventually_subset
    (fun L ↦ L.val.isCompact.isClosed) x)).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL, hzL⟩ := hT.exists_mem (x + t • (x - y))
  have hxL : x ∈ (L : Set E) := hsub (a := ⟨L, hL⟩) hzL
  have hseg : x ∈ openSegment ℝ y (x + t • (x - y)) := by
    have _ : (0 : ℝ) < t := ht
    refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity,
      by rw [← add_div, add_comm, div_self (by positivity)], ?_⟩
    match_scalars <;> field_simp
    ring
  have hzK := ((hT'.isExposed_inter hL hK).isExtreme.right_mem_of_mem_openSegment
    (hy' L hL (hcell L hL hxL)) hzL ⟨hxL, hex.subset hxF⟩ hseg).2
  exact hex.isExtreme.left_mem_of_mem_openSegment (hy' K hK hex.subset) hzK hxF hseg

/-- **The faces of a face-to-face tessellation are the nonempty intersections of finitely many
cells**: a nonempty compact set is a `k`-face exactly when it is such an intersection and its affine
hull has dimension `k`. -/
theorem mem_tessFaces_iff_exists_finset (hT : IsTessellation T) (hT' : IsFaceToFace T) :
    F ∈ tessFaces k T ↔ finrank ℝ (vectorSpan ℝ (F : Set E)) = k ∧
      ∃ s : Finset (NonemptyCompacts E), s.Nonempty ∧ (∀ K ∈ s, K ∈ T) ∧
        (F : Set E) = ⋂ K ∈ s, (K : Set E) := by
  constructor
  · intro hF
    obtain ⟨K, hK, hFK⟩ := mem_tessFaces.1 hF
    obtain ⟨hex, hdim⟩ := mem_faces.1 hFK
    have hfin : {K ∈ T | (F : Set E) ⊆ K}.Finite :=
      (hT.finite_setOf_inter_nonempty F.isCompact).subset fun L hL ↦
        ⟨hL.1, F.nonempty.mono fun x hx ↦ ⟨hL.2 hx, hx⟩⟩
    refine ⟨hdim, hfin.toFinset, ⟨K, hfin.mem_toFinset.2 ⟨hK, hex.subset⟩⟩,
      fun L hL ↦ (hfin.mem_toFinset.1 hL).1, ?_⟩
    simp only [hfin.mem_toFinset, hT.biInter_cells_eq hT' hF]
  · rintro ⟨rfl, s, hs, hsT, hF⟩
    exact hT'.mem_tessFaces_of_eq_biInter hs hsT hF

end IsTessellation

end TauCeti
