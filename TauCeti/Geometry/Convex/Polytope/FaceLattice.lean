/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import TauCeti.Geometry.Convex.Polytope.Basic
public import TauCeti.Order.Thin
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.Face.Ridge
import TauCeti.Order.Grade.Height

/-!
# The face lattice of a convex polytope

The *faces* of a set `P` in a real topological vector space are its exposed subsets. Ordered by
inclusion they form a poset `TauCeti.Face P` with least element `∅`, greatest element `P`, and
intersections as meets.

The *rank* of a face is its dimension plus one, and the rank of the empty face is `0`
(`TauCeti.faceRank`). For a convex polytope in a finite-dimensional space the face lattice is finite
and graded by the rank: the rank increases strictly along strict inclusions, and by exactly one
when a face covers another. It also has the *diamond property*: between two faces `F ⊆ G` whose
ranks differ by two there are exactly two further faces. For example, a vertex of a polygon lies on
exactly two edges, an edge of a three-dimensional polytope lies in exactly two facets, and an edge
has exactly two vertices.

## Main definitions

* `TauCeti.Face P`: the poset of faces of `P`.
* `TauCeti.faceRank F`: the rank of a face, `0` for `∅` and `dim F + 1` otherwise.
* `TauCeti.IsConvexPolyhedron.iicOrderIsoFace`: the faces contained in a face `F` of a
  polyhedron form the face lattice of `F`.
* `TauCeti.IsConvexPolytope.gradeMinOrderFace`: the grading of the face lattice by `faceRank`.

## Main results

* `TauCeti.strictMono_faceRank`: the rank is strictly monotone on faces.
* `TauCeti.IsConvexPolytope.faceRank_eq_add_one_of_covBy`: the rank increases by one along covers.
* `TauCeti.IsConvexPolytope.ncard_Ioo_eq_two`: the diamond property.
* `TauCeti.IsConvexPolytope.isThin_face`: the face lattice of a polytope is thin.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Theorem 2.7.
-/

public section

open Set Module

namespace TauCeti

section Rank

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E}

open Classical in
/-- The **rank** of a face `F` in the face lattice of a polytope: `0` if `F` is empty, and one more
than the dimension of the affine hull of `F` otherwise. The dimension is a `finrank`, so it is
meaningful when the affine hull is finite-dimensional, as it is for every face of a polytope. -/
noncomputable def faceRank (F : Set E) : ℕ :=
  if F.Nonempty then finrank ℝ (vectorSpan ℝ F) + 1 else 0

/-- The empty face has rank zero. -/
@[simp]
theorem faceRank_empty : faceRank (∅ : Set E) = 0 := by
  simp [faceRank]

/-- The rank of a nonempty face is its dimension plus one. -/
theorem faceRank_of_nonempty (hF : F.Nonempty) :
    faceRank F = finrank ℝ (vectorSpan ℝ F) + 1 :=
  ite_eq_left hF

/-- Only the empty face has rank zero. -/
@[simp]
theorem faceRank_eq_zero_iff : faceRank F = 0 ↔ F = ∅ := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · simp [faceRank_of_nonempty hF, hF.ne_empty]

/-- A point has rank one. -/
@[simp]
theorem faceRank_singleton (x : E) : faceRank {x} = 1 := by
  rw [faceRank_of_nonempty (singleton_nonempty x), vectorSpan_singleton, finrank_bot]

/-- The faces of rank one are the points. -/
theorem faceRank_eq_one_iff [FiniteDimensional ℝ (vectorSpan ℝ F)] :
    faceRank F = 1 ↔ ∃ x, F = {x} := by
  refine ⟨fun h => ?_, by rintro ⟨x, rfl⟩; exact faceRank_singleton x⟩
  have hne : F.Nonempty := ne_empty_iff_nonempty.mp fun he => by simp [he] at h
  rw [faceRank_of_nonempty hne, Nat.add_eq_right, Submodule.finrank_eq_zero,
    vectorSpan_eq_bot_iff_subsingleton] at h
  exact exists_eq_singleton_iff_nonempty_subsingleton.mpr ⟨hne, h⟩

end Rank

section Face

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P F : Set E}

/-- The **faces** of a set `P`: its exposed subsets, ordered by inclusion. The empty set and `P`
itself are faces. -/
abbrev Face (P : Set E) : Type _ :=
  {F : Set E // IsExposed ℝ P F}

namespace Face

/-- The least face is the empty set and the greatest face is the whole set. -/
instance : BoundedOrder (Face P) where
  top := ⟨P, .refl P⟩
  le_top F := F.property.subset
  bot := ⟨∅, isExposed_empty⟩
  bot_le F := empty_subset (F : Set E)

/-- The meet of two faces is their intersection. -/
instance : SemilatticeInf (Face P) :=
  Subtype.semilatticeInf fun _ _ hF hG => hF.inter hG

@[simp]
theorem coe_top : ((⊤ : Face P) : Set E) = P := (rfl)

@[simp]
theorem coe_bot : ((⊥ : Face P) : Set E) = ∅ := (rfl)

@[simp]
theorem coe_inf (F G : Face P) : ((F ⊓ G : Face P) : Set E) = (F : Set E) ∩ G := (rfl)

end Face

/-- A proper face has smaller rank than the whole set. -/
theorem _root_.IsExposed.faceRank_lt [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hne : F ≠ P) : faceRank F < faceRank P := by
  rcases F.eq_empty_or_nonempty with rfl | hF₀
  · simpa [Nat.pos_iff_ne_zero] using hne.symm
  · rw [faceRank_of_nonempty hF₀, faceRank_of_nonempty (hF₀.mono hF.subset),
      Nat.add_lt_add_iff_right]
    exact (Submodule.finrank_mono (vectorSpan_mono ℝ hF.subset)).lt_of_ne fun h =>
      hne (hF.eq_of_finrank_vectorSpan_eq hF₀ h)

/-- The rank is strictly monotone on the faces of a set with finite-dimensional affine hull. -/
theorem strictMono_faceRank [FiniteDimensional ℝ (vectorSpan ℝ P)] :
    StrictMono fun F : Face P => faceRank (F : Set E) := fun F G h =>
  have : FiniteDimensional ℝ (vectorSpan ℝ (G : Set E)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ G.property.subset)
  (F.property.mono G.property.subset h.le).faceRank_lt fun he => h.ne (Subtype.ext he)

private theorem lt_of_le_of_faceRank_lt {F G : Face P} (h : F ≤ G)
    (hr : faceRank (F : Set E) < faceRank (G : Set E)) : F < G :=
  h.lt_of_ne fun he => hr.ne (by rw [he])

end Face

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

end IsConvexPolyhedron

namespace IsConvexPolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}

/-- A convex polytope has finitely many faces. -/
theorem finite_face (hP : IsConvexPolytope P) : Finite (Face P) :=
  hP.finite_setOf_isExposed.to_subtype

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Every proper inclusion of faces `F ⊂ G` of a convex polytope factors through a face `H ⊇ F`
whose rank is one less than that of `G`. -/
theorem exists_le_lt_faceRank_add_one_eq (hP : IsConvexPolytope P) {F G : Face P} (h : F < G) :
    ∃ H : Face P, F ≤ H ∧ H < G ∧ faceRank (H : Set E) + 1 = faceRank (G : Set E) := by
  have hPG := hP.of_isExposed G.property
  have htrans {H : Set E} (hH : IsExposed ℝ (G : Set E) H) : IsExposed ℝ P H :=
    G.property.trans_of_isConvexPolyhedron hH hP.isConvexPolyhedron
  -- If `F` is nonempty, `H` is a facet of `G` containing `F` and missing a point of `G`.
  have main {F : Face P} (h : F < G) (hF : (F : Set E).Nonempty) :
      ∃ H : Face P, F ≤ H ∧ H < G ∧ faceRank (H : Set E) + 1 = faceRank (G : Set E) := by
    obtain ⟨y, hy, hyF⟩ := exists_of_ssubset h
    obtain ⟨H, hH, hd, hFH, hyH⟩ := (F.property.mono G.property.subset h.le)
      |>.exists_facet_containing_of_notMem hPG.isConvexPolyhedron hF hy hyF
    refine ⟨⟨H, htrans hH⟩, hFH, ⟨hH.subset, fun hGH => hyH (hGH hy)⟩, ?_⟩
    rw [faceRank_of_nonempty (hF.mono hFH), faceRank_of_nonempty (hF.mono h.le), ← hd]
  rcases (F : Set E).eq_empty_or_nonempty with hF | hF
  · -- Otherwise start from a vertex `v` of `G`.
    have hbot : F = ⊥ := Subtype.ext hF
    subst hbot
    have hG : (G : Set E).Nonempty := ne_empty_iff_nonempty.mp fun he => h.ne' (Subtype.ext he)
    obtain ⟨v, hv⟩ := hPG.extremePoints_nonempty hG
    let V : Face P := ⟨{v}, htrans (hPG.isConvexPolyhedron.isExposed_singleton hv)⟩
    have hVG : V ≤ G := singleton_subset_iff.mpr hv.1
    rcases hVG.eq_or_lt with hV | hV
    · exact ⟨⊥, le_rfl, h, by simp [← hV, V]⟩
    · obtain ⟨H, -, hH⟩ := main hV (singleton_nonempty v)
      exact ⟨H, bot_le, hH⟩
  · exact main h hF

/-- If a face of a convex polytope covers another, its rank is one more. -/
theorem faceRank_eq_add_one_of_covBy (hP : IsConvexPolytope P) {F G : Face P} (h : F ⋖ G) :
    faceRank (G : Set E) = faceRank (F : Set E) + 1 := by
  obtain ⟨H, hFH, hHG, hr⟩ := hP.exists_le_lt_faceRank_add_one_eq h.lt
  obtain rfl : F = H := hFH.eq_of_not_lt fun hlt => h.2 hlt hHG
  exact hr.symm

/-- The face lattice of a convex polytope is graded by the rank of the faces. -/
@[instance_reducible]
noncomputable def gradeMinOrderFace (hP : IsConvexPolytope P) : GradeMinOrder ℕ (Face P) where
  grade F := faceRank (F : Set E)
  grade_strictMono := strictMono_faceRank
  covBy_grade _ _ h := Nat.covBy_iff_add_one_eq.mpr (hP.faceRank_eq_add_one_of_covBy h).symm
  isMin_grade F hF := by simp [isMin_iff_eq_bot.mp hF]

/-- In every grading of the face lattice of a convex polytope by natural numbers in which the empty
face has grade zero, the grade of a face is its rank. -/
theorem grade_eq_faceRank [GradeMinOrder ℕ (Face P)] (hP : IsConvexPolytope P) (F : Face P) :
    grade ℕ F = faceRank (F : Set E) :=
  GradeMinOrder.grade_eq_grade _ hP.gradeMinOrderFace F

/-- The nonempty proper faces of a face of rank two are its two vertices. -/
private theorem ncard_Ioo_bot_eq_two (hP : IsConvexPolytope P) {G : Face P}
    (hr : faceRank (G : Set E) = 2) : (Ioo ⊥ G).ncard = 2 := by
  have hPG := hP.of_isExposed G.property
  have hG : (G : Set E).Nonempty := ne_empty_iff_nonempty.mp fun he => by simp [he] at hr
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← hPG.ncard_extremePoints_eq_two
    (by rw [faceRank_of_nonempty hG] at hr; omega),
    ← ncard_image_of_injective _ (singleton_injective (α := E))]
  congr 1
  ext H
  constructor
  · rintro ⟨H, ⟨hH, hHG⟩, rfl⟩
    have h₁ := strictMono_faceRank hH
    have h₂ := strictMono_faceRank hHG
    simp only [Face.coe_bot, faceRank_empty] at h₁ h₂
    obtain ⟨x, hx⟩ := faceRank_eq_one_iff.mp (show faceRank (H : Set E) = 1 by omega)
    exact ⟨x, isExtreme_singleton.mp (hx ▸ (H.property.mono G.property.subset hHG.le).isExtreme),
      hx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hxP := G.property.trans_of_isConvexPolyhedron
      (hPG.isConvexPolyhedron.isExposed_singleton hx) hP.isConvexPolyhedron
    exact ⟨⟨{x}, hxP⟩, ⟨lt_of_le_of_faceRank_lt bot_le (by simp),
      lt_of_le_of_faceRank_lt (singleton_subset_iff.mpr hx.1) (by simp [hr])⟩, rfl⟩

/-- **The diamond property.** If the ranks of two faces `F ⊆ G` of a convex polytope differ by two,
there are exactly two faces strictly between `F` and `G`. -/
theorem ncard_Ioo_eq_two (hP : IsConvexPolytope P) {F G : Face P} (h : F ≤ G)
    (hr : faceRank (G : Set E) = faceRank (F : Set E) + 2) : (Ioo F G).ncard = 2 := by
  rcases (F : Set E).eq_empty_or_nonempty with hF | hF
  · obtain rfl : F = ⊥ := Subtype.ext hF
    exact hP.ncard_Ioo_bot_eq_two (by simpa using hr)
  -- The faces strictly between `F` and `G` are the facets of `G` containing `F`.
  have hG : (G : Set E).Nonempty := hF.mono h
  rw [faceRank_of_nonempty hG, faceRank_of_nonempty hF] at hr
  rw [← ncard_image_of_injective _ Subtype.val_injective,
    ← (F.property.mono G.property.subset h).ncard_setOf_facet_containing_eq_two
      (hP.of_isExposed G.property).isConvexPolyhedron hF (by omega)]
  congr 1
  ext H
  constructor
  · rintro ⟨H, ⟨hFH, hHG⟩, rfl⟩
    have h₁ := strictMono_faceRank hFH
    have h₂ := strictMono_faceRank hHG
    simp only [faceRank_of_nonempty hF, faceRank_of_nonempty hG,
      faceRank_of_nonempty (hF.mono hFH.le)] at h₁ h₂
    exact ⟨H.property.mono G.property.subset hHG.le, by omega, hFH.le⟩
  · rintro ⟨hH, hd, hFH⟩
    have hHr := faceRank_of_nonempty (hF.mono hFH)
    refine ⟨⟨H, G.property.trans_of_isConvexPolyhedron hH hP.isConvexPolyhedron⟩,
      ⟨lt_of_le_of_faceRank_lt hFH ?_, lt_of_le_of_faceRank_lt hH.subset ?_⟩, rfl⟩
    · rw [hHr, faceRank_of_nonempty hF]
      omega
    · rw [hHr, faceRank_of_nonempty hG]
      omega

/-- The face lattice of a convex polytope is thin: every interval of length two has exactly four
elements. -/
theorem isThin_face (hP : IsConvexPolytope P) : IsThin (Face P) :=
  isThin_iff_ncard_Ioo.mpr fun _ _ _ hxy hyz =>
    hP.ncard_Ioo_eq_two (hxy.le.trans hyz.le) <| by
      rw [hP.faceRank_eq_add_one_of_covBy hyz, hP.faceRank_eq_add_one_of_covBy hxy]

end IsConvexPolytope

end TauCeti
