/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.HeartSlice
public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure

/-!
# The slicing with a given heart

Let `A` be a property of objects of a pretriangulated category `C`, with its phase slices
`A.slice φ` (`CategoryTheory.ObjectProperty.slice`). Bridgeland's Lemma 3.2 characterizes the
hearts of bounded t-structures by two conditions on `A`:

* (a) `Hom(X⟦k₁⟧, Y⟦k₂⟧) = 0` for `X, Y ∈ A` and integers `k₁ > k₂`;
* (b) every nonzero object `E` has a finite filtration `E₀ ⟶ E₁ ⟶ ⋯ ⟶ Eₙ = E`, with `E₀` a
  zero object, by distinguished triangles `Eᵢ₋₁ ⟶ Eᵢ ⟶ Aᵢ ⟶ Eᵢ₋₁⟦1⟧` with `Aᵢ ∈ A⟦kᵢ⟧` for
  integers `k₁ > ⋯ > kₙ`.

Condition (b) says that every object has a Harder–Narasimhan filtration with respect to the slices
of `A`: the nonzero factors of such a filtration have integer phases `kᵢ + 1`. Condition (a) is the
hom-vanishing axiom of a slicing for the slices of `A`, and the slices of an isomorphism-closed `A`
satisfy its shift axiom. So for such an `A` the two conditions make the slices of `A` a slicing
`TauCeti.Slicing.ofHeart A ha hb`. Its objects with phases in a set containing exactly one integer
`n` form the slice `A.slice n`, so that for `[IsTriangulated C]` the heart of its t-structure at
`a` is the slice `A.slice (⌊a⌋ + 1)`, and at any `a ∈ [0, 1)` it is `A` itself when `A` contains
the zero objects. Since the t-structures of a slicing are bounded, this is the direction of
Lemma 3.2 from the two conditions to a bounded t-structure; both directions together are
`CategoryTheory.Triangulated.TStructure.exists_bounded_heart_eq_iff`.

## Main definitions

* `TauCeti.Slicing.ofHeart`: the slicing with slices `A.slice`, for an isomorphism-closed `A`
  satisfying (a) and (b).

## Main results

* `TauCeti.Slicing.interval_ofHeart`: the objects of `TauCeti.Slicing.ofHeart A ha hb` with phases
  in a set whose one integer is `n` form `A.slice n`.
* `TauCeti.Slicing.heart_tStructure_ofHeart`, `TauCeti.Slicing.heart_tStructure_ofHeart_of_mem_Ico`:
  the heart of its t-structure at `a` is `A.slice (⌊a⌋ + 1)`, and at any `a ∈ [0, 1)` it is `A`,
  for `[A.ContainsZero]`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 3.2.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (A : ObjectProperty C) [A.IsClosedUnderIsomorphisms]
  (ha : ∀ ⦃k₁ k₂ : ℤ⦄, k₂ < k₁ → ∀ ⦃X Y : C⦄, A X → A Y → ∀ f : X⟦k₁⟧ ⟶ Y⟦k₂⟧, f = 0)
  (hb : ∀ E : C, Nonempty (HNFiltration A.slice E))

/-- The slicing with slices `A.slice` (Bridgeland, Lemma 3.2), for an isomorphism-closed property
of objects `A` satisfying Bridgeland's conditions: (a) `Hom(X⟦k₁⟧, Y⟦k₂⟧) = 0` for `X, Y ∈ A` and
integers `k₁ > k₂`, and (b) every object has a Harder–Narasimhan filtration with respect to the
slices of `A`, whose nonzero factors lie in shifts `A⟦k₁⟧, …, A⟦kₙ⟧` with `k₁ > ⋯ > kₙ`. -/
def ofHeart : Slicing C where
  P := A.slice
  isClosedUnderIsomorphisms _ := inferInstance
  containsZero _ := inferInstance
  shift_iff := A.slice_shift_one_iff
  hom_eq_zero := A.slice_hom_eq_zero ha
  nonempty_hnFiltration := hb

/-- The slices of `TauCeti.Slicing.ofHeart A ha hb` are the slices `A.slice` of `A`. -/
@[simp]
lemma ofHeart_P : (ofHeart A ha hb).P = A.slice := (rfl)

/-- The objects of `TauCeti.Slicing.ofHeart A ha hb` with phases in a set `I` whose one integer is
`n` form the slice `A.slice n`. -/
theorem interval_ofHeart {I : Set ℝ} {n : ℤ} (hn : (n : ℝ) ∈ I)
    (hI : ∀ m : ℤ, (m : ℝ) ∈ I → m = n) : (ofHeart A ha hb).interval I = A.slice n := by
  rw [← ofHeart_P A ha hb]
  refine interval_eq_P_of_forall _ hn fun ψ hψ X hX hX0 ↦ ?_
  rw [ofHeart_P] at hX
  obtain ⟨m, rfl⟩ := A.exists_intCast_eq_of_slice hX hX0
  rw [hI m hψ]

section TStructure

variable [IsTriangulated C]

/-- The heart of the t-structure at `a` of `TauCeti.Slicing.ofHeart A ha hb` is the slice
`A.slice (⌊a⌋ + 1)` of the one integer phase in `(a, a + 1]`. -/
theorem heart_tStructure_ofHeart (a : ℝ) :
    ((ofHeart A ha hb).tStructure a).heart = A.slice ((⌊a⌋ + 1 : ℤ) : ℝ) := by
  rw [heart_tStructure]
  refine interval_ofHeart A ha hb ⟨?_, ?_⟩ fun m hm ↦ ?_
  · exact_mod_cast Int.lt_floor_add_one a
  · exact_mod_cast add_le_add_left (Int.floor_le a) 1
  · have h : ⌊a⌋ = m - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hm.2], by
      push_cast; linarith [hm.1]⟩
    lia

/-- For `A` containing the zero objects, the heart of the t-structure at any `a ∈ [0, 1)` of
`TauCeti.Slicing.ofHeart A ha hb` is `A`: so `A` is the heart of a bounded t-structure. -/
theorem heart_tStructure_ofHeart_of_mem_Ico [A.ContainsZero] {a : ℝ} (h : a ∈ Ico 0 1) :
    ((ofHeart A ha hb).tStructure a).heart = A := by
  rw [heart_tStructure_ofHeart, Int.floor_eq_zero_iff.2 h, zero_add, Int.cast_one, slice_one]

end TStructure

end TauCeti.Slicing
