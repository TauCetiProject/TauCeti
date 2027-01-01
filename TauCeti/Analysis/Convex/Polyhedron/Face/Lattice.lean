/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Exposed.Face
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import Mathlib.Data.Set.Card
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.Face.Ridge

/-!
# The face lattice of a convex polyhedron

The faces of a convex polyhedron contained in a face `F` are the faces of `F`. Above a nonempty face
the face lattice behaves like that of a polytope, even if the polyhedron is unbounded:

* if the affine hull of the polyhedron is finite-dimensional, a proper inclusion `F ⊂ G` of faces
  factors through a face of rank one less than `G`;
* if the ranks of two faces `F ⊆ G` differ by two, there are exactly two faces strictly between
  them.

Both can fail when `F` is empty: a line has no proper nonempty face, and a ray has only one vertex.

## Main definitions

* `TauCeti.IsConvexPolyhedron.iicOrderIsoFace`: the faces contained in a face `F` of a
  polyhedron form the face lattice of `F`.

## Main results

* `TauCeti.IsConvexPolyhedron.exists_le_lt_faceRank_add_one_eq_of_nonempty`: if the affine hull
  of the polyhedron is finite-dimensional, a proper inclusion of faces, the smaller one nonempty,
  factors through a face of rank one less than the larger.
* `TauCeti.IsConvexPolyhedron.ncard_Ioo_eq_two_of_nonempty`: the diamond property over a nonempty
  face.
-/

public section

open Set Module

namespace TauCeti

namespace IsConvexPolyhedron

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}

/-- The faces of a convex polyhedron contained in a face `F` form the face lattice of `F`. -/
def iicOrderIsoFace (hP : IsConvexPolyhedron P) (F : Face P) : Iic F ≃o Face (F : Set E) where
  toFun G := ⟨G, (G : Face P).property.mono F.property.subset G.property⟩
  invFun G := ⟨⟨G, F.property.trans_of_isConvexPolyhedron G.property hP⟩, G.property.subset⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_iicOrderIsoFace_apply (hP : IsConvexPolyhedron P) (F : Face P) (G : Iic F) :
    (hP.iicOrderIsoFace F G : Set E) = (G : Face P) := (rfl)

@[simp]
theorem coe_iicOrderIsoFace_symm_apply (hP : IsConvexPolyhedron P) (F : Face P)
    (G : Face (F : Set E)) : (((hP.iicOrderIsoFace F).symm G : Face P) : Set E) = G := (rfl)

variable {F G : Face P}

/-- In a convex polyhedron with finite-dimensional affine hull, every proper inclusion of faces
`F ⊂ G` with `F` nonempty factors through a face `H ⊇ F` whose rank is one less than that of `G`. -/
theorem exists_le_lt_faceRank_add_one_eq_of_nonempty [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hP : IsConvexPolyhedron P) (hF : (F : Set E).Nonempty) (h : F < G) :
    ∃ H : Face P, F ≤ H ∧ H < G ∧ faceRank (H : Set E) + 1 = faceRank (G : Set E) := by
  have : FiniteDimensional ℝ (vectorSpan ℝ (G : Set E)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ G.property.subset)
  -- `H` is a facet of `G` containing `F` and missing a point of `G`.
  obtain ⟨y, hy, hyF⟩ := exists_of_ssubset h
  obtain ⟨H, hH, hd, hFH, hyH⟩ := (F.property.mono G.property.subset h.le)
    |>.exists_facet_containing_of_notMem
      (G.property.isExtreme.isConvexPolyhedron hP (G.property.convex hP.convex)) hF hy hyF
  refine ⟨⟨H, G.property.trans_of_isConvexPolyhedron hH hP⟩, hFH,
    ⟨hH.subset, fun hGH => hyH (hGH hy)⟩, ?_⟩
  rw [(hF.mono hFH).faceRank_eq, (hF.mono h.le).faceRank_eq, ← hd]

/-- **The diamond property over a nonempty face.** If the ranks of two faces `F ⊆ G` of a convex
polyhedron differ by two and `F` is nonempty, there are exactly two faces strictly between `F` and
`G`. The polyhedron may be unbounded. -/
theorem ncard_Ioo_eq_two_of_nonempty (hP : IsConvexPolyhedron P) (hF : (F : Set E).Nonempty)
    (h : F ≤ G) (hr : faceRank (G : Set E) = faceRank (F : Set E) + 2) : (Ioo F G).ncard = 2 := by
  -- The faces strictly between `F` and `G` are the facets of `G` containing `F`.
  have hG : (G : Set E).Nonempty := hF.mono h
  rw [hG.faceRank_eq, hF.faceRank_eq] at hr
  have : FiniteDimensional ℝ (vectorSpan ℝ (G : Set E)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  rw [← ncard_image_of_injective _ Subtype.val_injective,
    ← (F.property.mono G.property.subset h).ncard_setOf_facet_containing_eq_two
      (G.property.isExtreme.isConvexPolyhedron hP (G.property.convex hP.convex)) hF (by omega)]
  congr 1
  ext H
  constructor
  · rintro ⟨H, ⟨hFH, hHG⟩, rfl⟩
    have hHG' := H.property.mono G.property.subset hHG.le
    have : FiniteDimensional ℝ (vectorSpan ℝ (H : Set E)) :=
      Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hHG'.subset)
    have h₁ := (F.property.mono H.property.subset hFH.le).faceRank_lt
      fun he => hFH.ne (Subtype.ext he)
    have h₂ := hHG'.faceRank_lt fun he => hHG.ne (Subtype.ext he)
    simp only [hF.faceRank_eq, hG.faceRank_eq, (hF.mono hFH.le).faceRank_eq] at h₁ h₂
    exact ⟨hHG', by omega, hFH.le⟩
  · rintro ⟨hH, hd, hFH⟩
    refine ⟨⟨H, G.property.trans_of_isConvexPolyhedron hH hP⟩,
      ⟨lt_of_le_of_ne hFH fun he => ?_, lt_of_le_of_ne hH.subset fun he => ?_⟩, rfl⟩
    · have : (F : Set E) = H := congrArg Subtype.val he
      rw [this] at hr
      omega
    · have : H = (G : Set E) := congrArg Subtype.val he
      rw [this] at hd
      omega

end IsConvexPolyhedron

end TauCeti
