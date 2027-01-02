/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed

/-!
# The poset of faces of a set and their rank

The *faces* of a set `P` in a real topological vector space are its exposed subsets. Ordered by
inclusion they form a poset `Set.Face P` with least element `∅`, greatest element `P`, and
intersections as meets.

The *rank* of a face is its dimension plus one, and the rank of the empty face is `0`
(`Set.faceRank`). It increases strictly along strict inclusions of faces when the affine hull of
`P` is finite-dimensional. A simplex, the convex hull of a finite affinely independent set, has
rank the number of its vertices. A *facet* of `P` is a nonempty face of dimension one less than
`P` (`Set.IsFacet`). Neither the poset, nor the rank, nor facets require `P` to be convex.

## Main definitions

* `Set.Face P`: the poset of faces of `P`.
* `Set.faceRank F`: the rank of a face, `0` for `∅` and `dim F + 1` otherwise.
* `Set.IsFacet P F`: `F` is a facet of `P`.

## Main results

* `AffineIndependent.faceRank_convexHull`: the rank of a simplex is its number of vertices.
* `Set.IsFacet.ne`: a facet is a proper face.
* `Set.IsFacet.faceRank_add_one`: a facet has rank one less than the whole set.
* `IsExposed.faceRank_lt`: a proper face of a set with finite-dimensional affine hull has smaller
  rank than the whole set.
* `Set.faceRank_strictMono`: the rank is strictly monotone on the faces of such a set.
-/

public section

open Module

namespace Set

section Rank

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E}

open Classical in
/-- The **rank** of a face `F` in the face lattice of a set: `0` if `F` is empty, and one more
than the dimension of the affine hull of `F` otherwise. The dimension is a `finrank`, so it is
meaningful when the affine hull is finite-dimensional, as it is for every face of a polytope; a
nonempty set with infinite-dimensional affine hull has rank `1`. -/
noncomputable def faceRank (F : Set E) : ℕ :=
  if F.Nonempty then finrank ℝ (vectorSpan ℝ F) + 1 else 0

open Classical in
/-- The rank of a set, empty or not, in terms of its dimension. -/
theorem faceRank_def (F : Set E) :
    faceRank F = if F.Nonempty then finrank ℝ (vectorSpan ℝ F) + 1 else 0 := (rfl)

/-- The empty face has rank zero. -/
@[simp]
theorem faceRank_empty : faceRank (∅ : Set E) = 0 := by
  simp [faceRank]

/-- The rank of a nonempty face is its dimension plus one. -/
theorem Nonempty.faceRank_eq (hF : F.Nonempty) :
    faceRank F = finrank ℝ (vectorSpan ℝ F) + 1 :=
  ite_eq_left hF

/-- Only the empty face has rank zero. -/
@[simp]
theorem faceRank_eq_zero_iff : faceRank F = 0 ↔ F = ∅ := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · simp [hF.faceRank_eq, hF.ne_empty]

/-- A point has rank one. -/
@[simp]
theorem faceRank_singleton (x : E) : faceRank {x} = 1 := by
  rw [(singleton_nonempty x).faceRank_eq, vectorSpan_singleton, finrank_bot]

/-- A set with finite-dimensional affine hull has rank one exactly when it is a point. -/
theorem faceRank_eq_one_iff [FiniteDimensional ℝ (vectorSpan ℝ F)] :
    faceRank F = 1 ↔ ∃ x, F = {x} := by
  refine ⟨fun h => ?_, by rintro ⟨x, rfl⟩; exact faceRank_singleton x⟩
  have hne : F.Nonempty := ne_empty_iff_nonempty.mp fun he => by simp [he] at h
  rw [hne.faceRank_eq, Nat.add_eq_right, Submodule.finrank_eq_zero,
    vectorSpan_eq_bot_iff_subsingleton] at h
  exact exists_eq_singleton_iff_nonempty_subsingleton.mpr ⟨hne, h⟩

/-- The rank of a simplex, the convex hull of a finite affinely independent set, is the number of
its vertices. -/
theorem _root_.AffineIndependent.faceRank_convexHull {s : Set E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hfin : s.Finite) :
    faceRank (convexHull ℝ s) = s.ncard := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have := hfin.fintype
  have hpos : 0 < s.ncard := (ncard_pos hfin).mpr hne
  have hcard : Fintype.card s = (s.ncard - 1) + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.sub_add_cancel hpos]
  have hrank := hs.finrank_vectorSpan hcard
  rw [Subtype.range_coe] at hrank
  rw [(convexHull_nonempty_iff.mpr hne).faceRank_eq, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan, hrank, Nat.sub_add_cancel hpos]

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

/-- A **facet** of a set `P`: a nonempty face of `P` whose dimension is one less than that of `P`.
The empty set and a point have no facets. -/
structure IsFacet (P F : Set E) : Prop where
  /-- A facet is a face. -/
  isExposed : IsExposed ℝ P F
  /-- A facet is nonempty. -/
  nonempty : F.Nonempty
  /-- A facet has codimension one. -/
  finrank_vectorSpan_add_one : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P)

/-- A facet is a nonempty face of codimension one. -/
theorem isFacet_iff : IsFacet P F ↔ IsExposed ℝ P F ∧ F.Nonempty ∧
    finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P) :=
  ⟨fun h => ⟨h.isExposed, h.nonempty, h.finrank_vectorSpan_add_one⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- A facet is a proper face. -/
theorem IsFacet.ne (h : IsFacet P F) : F ≠ P := by
  rintro rfl
  have := h.finrank_vectorSpan_add_one
  omega

/-- A facet has rank one less than the whole set. -/
theorem IsFacet.faceRank_add_one (h : IsFacet P F) : faceRank F + 1 = faceRank P := by
  rw [h.nonempty.faceRank_eq, (h.nonempty.mono h.isExposed.subset).faceRank_eq,
    h.finrank_vectorSpan_add_one]

/-- A proper face of a set with finite-dimensional affine hull has smaller rank than the whole
set. -/
theorem _root_.IsExposed.faceRank_lt [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hne : F ≠ P) : faceRank F < faceRank P := by
  rcases F.eq_empty_or_nonempty with rfl | hF₀
  · simpa [Nat.pos_iff_ne_zero] using hne.symm
  · rw [hF₀.faceRank_eq, (hF₀.mono hF.subset).faceRank_eq, Nat.add_lt_add_iff_right]
    exact (Submodule.finrank_mono (vectorSpan_mono ℝ hF.subset)).lt_of_ne fun h =>
      hne (hF.eq_of_finrank_vectorSpan_eq hF₀ h)

/-- The rank is strictly monotone on the faces of a set with finite-dimensional affine hull. -/
theorem faceRank_strictMono [FiniteDimensional ℝ (vectorSpan ℝ P)] :
    StrictMono fun F : Face P => faceRank (F : Set E) := fun F G h =>
  have : FiniteDimensional ℝ (vectorSpan ℝ (G : Set E)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ G.property.subset)
  (F.property.mono G.property.subset h.le).faceRank_lt fun he => h.ne (Subtype.ext he)

end Face

end Set
