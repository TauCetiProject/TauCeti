/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import TauCeti.Analysis.Convex.Exposed.Face
public import TauCeti.Geometry.Convex.Polytope.Basic
public import TauCeti.Order.Thin
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.Face.Lattice
import TauCeti.Order.Grade
import TauCeti.Order.Grade.Height

/-!
# The face lattice of a convex polytope

For a convex polytope `P` in a finite-dimensional space the poset `Set.Face P` of its faces is
finite and graded by the rank `Set.faceRank`, which is `0` for the empty face and the dimension
plus one for the others: the rank increases strictly along strict inclusions, and by exactly one
when a face covers another. It also has the *diamond property*: between two faces `F ⊆ G` whose
ranks differ by two there are exactly two further faces. For example, a vertex of a polygon lies on
exactly two edges, an edge of a three-dimensional polytope lies in exactly two facets, and an edge
has exactly two vertices.

Over a nonempty face boundedness is not needed. There the rank increases by one along covers in
every convex polyhedron with finite-dimensional affine hull, and the diamond property holds in
every convex polyhedron; see `TauCeti.Analysis.Convex.Polyhedron.Face.Lattice`. Boundedness is used
only over the empty face.

## Main definitions

* `Set.IsConvexPolytope.gradeMinOrderFace`: the grading of the face lattice by `faceRank`.

## Main results

* `Set.IsConvexPolytope.faceRank_eq_add_one_of_covBy`: the rank increases by one along covers.
* `Set.IsConvexPolytope.ncard_Ioo_eq_two`: the diamond property.
* `Set.IsConvexPolytope.isThin_face`: the face lattice of a polytope is thin.
* `Set.IsConvexPolytope.exists_isExposed_finrank_vectorSpan_eq`: a nonempty polytope has a face of
  every dimension up to its own.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Theorem 2.7.
-/

public section

open TauCeti

namespace Set

namespace IsConvexPolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Every proper inclusion of faces `F ⊂ G` of a convex polytope in a finite-dimensional space
factors through a face `H ⊇ F` whose rank is one less than that of `G`. -/
theorem exists_le_lt_faceRank_add_one_eq (hP : IsConvexPolytope P) {F G : Face P} (h : F < G) :
    ∃ H : Face P, F ≤ H ∧ H < G ∧ faceRank (H : Set E) + 1 = faceRank (G : Set E) := by
  rcases (F : Set E).eq_empty_or_nonempty with hF | hF
  · -- If `F` is empty, start from a vertex `v` of `G`.
    obtain rfl : F = ⊥ := Subtype.ext hF
    have hPG := hP.of_isExposed G.property
    have hG : (G : Set E).Nonempty := ne_empty_iff_nonempty.mp fun he => h.ne' (Subtype.ext he)
    obtain ⟨v, hv⟩ := hPG.extremePoints_nonempty hG
    let V : Face P := ⟨{v}, G.property.trans_of_isConvexPolyhedron
      (hPG.isConvexPolyhedron.isExposed_singleton hv) hP.isConvexPolyhedron⟩
    have hVG : V ≤ G := singleton_subset_iff.mpr hv.1
    rcases hVG.eq_or_lt with hV | hV
    · exact ⟨⊥, le_rfl, h, by simp [← hV, V]⟩
    · obtain ⟨H, -, hH⟩ := hP.isConvexPolyhedron.exists_le_lt_faceRank_add_one_eq_of_nonempty
        (singleton_nonempty v) hV
      exact ⟨H, bot_le, hH⟩
  · exact hP.isConvexPolyhedron.exists_le_lt_faceRank_add_one_eq_of_nonempty hF h

/-- If a face of a convex polytope in a finite-dimensional space covers another, its rank is one
more. -/
theorem faceRank_eq_add_one_of_covBy (hP : IsConvexPolytope P) {F G : Face P} (h : F ⋖ G) :
    faceRank (G : Set E) = faceRank (F : Set E) + 1 := by
  obtain ⟨H, hFH, hHG, hr⟩ := hP.exists_le_lt_faceRank_add_one_eq h.lt
  obtain rfl : F = H := hFH.eq_of_not_lt fun hlt => h.2 hlt hHG
  exact hr.symm

/-- The face lattice of a convex polytope in a finite-dimensional space is graded by the rank of the
faces. -/
@[instance_reducible]
noncomputable def gradeMinOrderFace (hP : IsConvexPolytope P) : GradeMinOrder ℕ (Face P) :=
  have : _root_.Finite (Face P) := hP.finite_setOf_isExposed.to_subtype
  .ofCovBy (fun F => faceRank (F : Set E)) (fun F hF => by simp [isMin_iff_eq_bot.mp hF])
    fun _ _ => hP.faceRank_eq_add_one_of_covBy

/-- If the face lattice of a convex polytope in a finite-dimensional space is graded by natural
numbers with the empty face in grade zero, the grade of a face is its rank. -/
theorem grade_eq_faceRank [GradeMinOrder ℕ (Face P)] (hP : IsConvexPolytope P) (F : Face P) :
    grade ℕ F = faceRank (F : Set E) :=
  have : _root_.Finite (Face P) := hP.finite_setOf_isExposed.to_subtype
  (GradeMinOrder.grade_eq_grade _ hP.gradeMinOrderFace F).trans
    (GradeMinOrder.grade_ofCovBy _ _ _ F)

/-- The nonempty proper faces of a face of rank two are its two vertices. -/
private theorem ncard_Ioo_bot_eq_two (hP : IsConvexPolytope P) {G : Face P}
    (hr : faceRank (G : Set E) = 2) : (Ioo ⊥ G).ncard = 2 := by
  have hPG := hP.of_isExposed G.property
  have hG : (G : Set E).Nonempty := ne_empty_iff_nonempty.mp fun he => by simp [he] at hr
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← hPG.ncard_extremePoints_eq_two
    (by rw [hG.faceRank_eq] at hr; omega),
    ← ncard_image_of_injective _ (singleton_injective (α := E))]
  congr 1
  ext H
  constructor
  · rintro ⟨H, ⟨hH, hHG⟩, rfl⟩
    have h₁ := faceRank_strictMono hH
    have h₂ := faceRank_strictMono hHG
    simp only [Face.coe_bot, faceRank_empty] at h₁ h₂
    obtain ⟨x, hx⟩ := faceRank_eq_one_iff.mp (show faceRank (H : Set E) = 1 by omega)
    exact ⟨x, isExtreme_singleton.mp (hx ▸ (H.property.mono G.property.subset hHG.le).isExtreme),
      hx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hxP := G.property.trans_of_isConvexPolyhedron
      (hPG.isConvexPolyhedron.isExposed_singleton hx) hP.isConvexPolyhedron
    refine ⟨⟨{x}, hxP⟩, ⟨bot_lt_iff_ne_bot.mpr fun he => ?_,
      lt_of_le_of_ne (singleton_subset_iff.mpr hx.1) fun he => ?_⟩, rfl⟩
    · exact (singleton_nonempty x).ne_empty (congrArg Subtype.val he)
    · simp [← he] at hr

/-- **The diamond property.** If the ranks of two faces `F ⊆ G` of a convex polytope in a
finite-dimensional space differ by two, there are exactly two faces strictly between `F` and
`G`. -/
theorem ncard_Ioo_eq_two (hP : IsConvexPolytope P) {F G : Face P} (h : F ≤ G)
    (hr : faceRank (G : Set E) = faceRank (F : Set E) + 2) : (Ioo F G).ncard = 2 := by
  rcases (F : Set E).eq_empty_or_nonempty with hF | hF
  · obtain rfl : F = ⊥ := Subtype.ext hF
    exact hP.ncard_Ioo_bot_eq_two (by simpa using hr)
  · exact hP.isConvexPolyhedron.ncard_Ioo_eq_two_of_nonempty hF h hr

/-- The face lattice of a convex polytope in a finite-dimensional space is thin: every interval of
length two has exactly four elements. -/
theorem isThin_face (hP : IsConvexPolytope P) : IsThin (Face P) :=
  isThin_iff_ncard_Ioo.mpr fun _ _ _ hxy hyz =>
    hP.ncard_Ioo_eq_two (hxy.le.trans hyz.le) <| by
      rw [hP.faceRank_eq_add_one_of_covBy hyz, hP.faceRank_eq_add_one_of_covBy hxy]

/-- **A polytope has faces of every dimension.** A nonempty convex polytope in a finite-dimensional
space has a nonempty face of every dimension `k` up to its own. -/
theorem exists_isExposed_finrank_vectorSpan_eq (hP : IsConvexPolytope P) (hne : P.Nonempty)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ (vectorSpan ℝ P)) :
    ∃ F, IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = k := by
  let := hP.gradeMinOrderFace
  -- In the graded face lattice, the top face `P` lies above a face of every smaller grade.
  obtain ⟨F, -, hF⟩ := TauCeti.exists_le_grade_eq (x := (⊤ : Face P)) (k := k + 1)
    (by rw [hP.grade_eq_faceRank, Face.coe_top, hne.faceRank_eq]; omega)
  rw [hP.grade_eq_faceRank] at hF
  have hFne : (F : Set E).Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hF
  rw [hFne.faceRank_eq] at hF
  exact ⟨F, F.property, hFne, by omega⟩

end IsConvexPolytope

end Set
