/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Analysis.Convex.Exposed

/-!
# The poset of faces of a set and their rank

The *faces* of a set `P` in a real topological vector space are its exposed subsets. Ordered by
inclusion they form a poset `Set.Face P` with least element `∅`, greatest element `P`, and
intersections as meets.

The *rank* of a face is its dimension plus one, and the rank of the empty face is `0`
(`Set.faceRank`). It increases strictly along strict inclusions of faces when the affine hull of
`P` is finite-dimensional. Neither the poset nor the rank requires `P` to be convex.

## Main definitions

* `Set.Face P`: the poset of faces of `P`.
* `Set.faceRank F`: the rank of a face, `0` for `∅` and `dim F + 1` otherwise.
* `K.minExposedFace 𝕜 x`: the intersection of all exposed subsets of `K` containing `x`.

## Main results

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

section MinExposedFace

variable (𝕜 : Type*) [Semiring 𝕜] [Preorder 𝕜] [TopologicalSpace 𝕜]
variable {X : Type*} [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- The *minimal exposed face* of `K` at `x`: the intersection of all exposed subsets of `K`
that contain `x`. If no such subset exists then it is the entire space. The intersection
can fail to be exposed even at a point of `K`. For a point of a real convex polyhedron
with continuous addition and scalar multiplication, it is the
unique exposed face whose relative interior contains the point
(`TauCeti.IsConvexPolyhedron.isExposed_and_mem_intrinsicInterior_iff_eq_minExposedFace`). -/
def minExposedFace
    (K : Set X) (x : X) : Set X :=
  ⋂ F ∈ {F | IsExposed 𝕜 K F ∧ x ∈ F}, F

/-- The minimal exposed face of `K` at `x` is the intersection of the exposed subsets of `K`
containing `x`. -/
theorem minExposedFace_def
    (K : Set X) (x : X) :
    K.minExposedFace 𝕜 x = ⋂ F ∈ {F | IsExposed 𝕜 K F ∧ x ∈ F}, F := (rfl)

/-- A point lies in the minimal exposed face of `K` at `x` iff it lies in every exposed
subset of `K` containing `x`. -/
theorem mem_minExposedFace_iff
    {K : Set X} {x y : X} :
    y ∈ K.minExposedFace 𝕜 x ↔ ∀ F, IsExposed 𝕜 K F → x ∈ F → y ∈ F := by
  rw [minExposedFace_def, mem_iInter₂]
  exact ⟨fun h F hF hx => h F ⟨hF, hx⟩, fun h F hF => h F hF.1 hF.2⟩

/-- The point `x` belongs to its minimal exposed face in `K`. -/
@[simp]
theorem mem_minExposedFace_self
    (K : Set X) (x : X) : x ∈ K.minExposedFace 𝕜 x :=
  (mem_minExposedFace_iff 𝕜).2 fun _ _ hx => hx

variable {𝕜} in
/-- The minimal exposed face at `x` is contained in every exposed face containing `x`. -/
theorem _root_.IsExposed.minExposedFace_subset {K F : Set X} {x : X} (hF : IsExposed 𝕜 K F)
    (hxF : x ∈ F) : K.minExposedFace 𝕜 x ⊆ F :=
  fun _ hy => (mem_minExposedFace_iff 𝕜).mp hy F hF hxF

/-- At a point outside `K`, no exposed subset of `K` contains the point, so the intersection
defining the minimal exposed face is `univ`. -/
@[simp]
theorem minExposedFace_eq_univ_of_notMem {K : Set X} {x : X} (hx : x ∉ K) :
    K.minExposedFace 𝕜 x = univ := by
  refine eq_univ_of_forall fun _ => (mem_minExposedFace_iff 𝕜).mpr fun F hF hxF => ?_
  obtain ⟨l, hl⟩ := hF ⟨x, hxF⟩
  exact (hx (hl ▸ hxF).1).elim

/-- If only finitely many exposed subsets of `P` contain a point `x` of `P`, its minimal
exposed face is itself exposed. Ordered cancellation and continuity of scalar addition
allow finite nonempty intersections of exposed sets. -/
theorem Finite.isExposed_minExposedFace {𝕜 X : Type*} [Semiring 𝕜] [Preorder 𝕜]
    [IsOrderedCancelAddMonoid 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {P : Set X} {x : X}
    (hfin : {F | IsExposed 𝕜 P F ∧ x ∈ F}.Finite) (hx : x ∈ P) :
    IsExposed 𝕜 P (P.minExposedFace 𝕜 x) := by
  classical
  have hP : IsExposed 𝕜 P P := by
    intro _
    exact ⟨0, by ext x; simp⟩
  have hPmem : P ∈ (↑hfin.toFinset : Set (Set X)) :=
    hfin.mem_toFinset.mpr ⟨hP, hx⟩
  rw [minExposedFace_def, ← hfin.coe_toFinset, ← sInter_eq_biInter]
  suffices h : IsExposed 𝕜 P (P ∩ ⋂₀ (hfin.toFinset : Set (Set X))) by
    simpa only [inter_eq_right.mpr (sInter_subset_of_mem hPmem)] using h
  have hs : ∀ F ∈ hfin.toFinset, IsExposed 𝕜 P F := fun _ hF => (hfin.mem_toFinset.mp hF).1
  generalize hfin.toFinset = s at hs ⊢
  induction s using Finset.induction_on with
  | empty => simpa using hP
  | insert F s _ ih =>
    have hF := hs F (Finset.mem_insert_self _ _)
    have hi := ih fun G hG => hs G (Finset.mem_insert_of_mem hG)
    rw [Finset.coe_insert, Set.sInter_insert, Set.inter_left_comm P F]
    simpa only [inter_self] using hF.inter_inter hi

end MinExposedFace

end Set
