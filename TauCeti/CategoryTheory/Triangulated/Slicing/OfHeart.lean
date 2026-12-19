/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure

/-!
# The slicing with a given heart

Let `A` be a property of objects of a pretriangulated category `C`. Its *slices* are the
properties of objects `A.slice φ` indexed by real phases `φ`: for an integer `n` the slice
`A.slice n` is the shifted property `A⟦n - 1⟧`, made of the objects `X` with `X⟦1 - n⟧ ∈ A`
together with the zero objects, and the slices of non-integer phases consist of the zero objects.
With this indexing `A` is the slice of phase `1`, matching the convention that the objects of the
heart of a stability condition have phases in `(0, 1]`. The slices of the heart of a t-structure
are the slices of its slicing (`CategoryTheory.Triangulated.TStructure.slicing`).

Bridgeland's Lemma 3.2 characterizes the hearts of bounded t-structures by two conditions on `A`:

* (a) `Hom(X⟦k₁⟧, Y⟦k₂⟧) = 0` for `X, Y ∈ A` and integers `k₁ > k₂`;
* (b) every nonzero object `E` has a finite filtration `E₀ ⟶ E₁ ⟶ ⋯ ⟶ Eₙ = E`, with `E₀` a
  zero object, by distinguished triangles `Eᵢ₋₁ ⟶ Eᵢ ⟶ Aᵢ ⟶ Eᵢ₋₁⟦1⟧` with `Aᵢ ∈ A⟦kᵢ⟧` for
  integers `k₁ > ⋯ > kₙ`.

Condition (b) says that every object has a Harder–Narasimhan filtration with respect to the slices
of `A`: the nonzero factors of such a filtration have integer phases `kᵢ + 1`. Condition (a) is the
hom-vanishing axiom of a slicing for the slices of `A`, and they always satisfy its shift axiom. So
for an isomorphism-closed `A` the two conditions make the slices of `A` a slicing
`TauCeti.Slicing.ofHeart A ha hb`. Its objects with phases in a set containing exactly one integer
`n` form the slice `A.slice n`, so that when `C` is triangulated, the heart of its t-structure at
`a` is the slice `A.slice (⌊a⌋ + 1)`, and at `0` it is `A` itself when `A` contains the zero
objects.
Since the t-structures of a slicing are bounded, this is the direction of Lemma 3.2 from the two
conditions to a bounded t-structure; both directions together are
`CategoryTheory.Triangulated.TStructure.exists_bounded_heart_eq_iff`.

## Main definitions

* `CategoryTheory.ObjectProperty.slice`: the phase slices of a property of objects.
* `TauCeti.Slicing.ofHeart`: the slicing with slices `A.slice`, for `A` satisfying (a) and (b).

## Main results

* `CategoryTheory.ObjectProperty.slice_intCast`, `CategoryTheory.ObjectProperty.slice_one`: the
  slice of an integer phase `n` is `A` shifted by `n - 1`, and the slice of phase `1` is `A`.
* `CategoryTheory.ObjectProperty.slice_shift_one_iff`,
  `CategoryTheory.ObjectProperty.slice_hom_eq_zero`: the shift axiom of a slicing, and the
  hom-vanishing axiom under condition (a).
* `TauCeti.Slicing.interval_ofHeart`: the objects of `TauCeti.Slicing.ofHeart A ha hb` with phases
  in a set whose one integer is `n` form `A.slice n`.
* `TauCeti.Slicing.heart_tStructure_ofHeart`, `TauCeti.Slicing.heart_tStructure_zero_ofHeart`: the
  heart of its t-structure at `a` is `A.slice (⌊a⌋ + 1)`, and at `0` it is `A`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 3.2.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated ZeroObject

section Slice

variable {C : Type*} [Category* C] [HasShift C ℤ] (A : ObjectProperty C)

/-- The phase slices of a property of objects `A`, indexed by real phases, with `A` the slice of
phase `1`. For an integer `n`, `A.slice n` is the property `A` shifted by `n - 1`: the objects `X`
with `X⟦1 - n⟧ ∈ A`, together with the zero objects (`slice_intCast`). For a phase that is not an
integer it consists of the zero objects (`slice_iff_isZero`). -/
def slice (φ : ℝ) : ObjectProperty C :=
  fun X ↦ IsZero X ∨ ∃ n : ℤ, (n : ℝ) = φ ∧ A (X⟦1 - n⟧)

/-- An object lies in `A.slice φ` when it is zero, or when `φ` is an integer `n` and
`X⟦1 - n⟧ ∈ A`. -/
lemma slice_def (φ : ℝ) (X : C) :
    A.slice φ X ↔ IsZero X ∨ ∃ n : ℤ, (n : ℝ) = φ ∧ A (X⟦1 - n⟧) :=
  Iff.rfl

instance [A.IsClosedUnderIsomorphisms] (φ : ℝ) : (A.slice φ).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro (hX | ⟨n, hn, h⟩)
    · exact Or.inl (hX.of_iso e.symm)
    · exact Or.inr ⟨n, hn, A.prop_of_iso ((shiftFunctor C (1 - n)).mapIso e) h⟩

instance [HasZeroObject C] (φ : ℝ) : (A.slice φ).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, Or.inl (isZero_zero C)⟩

/-- A slice of `A` of a phase that is not an integer consists of the zero objects. -/
lemma slice_iff_isZero {φ : ℝ} (hφ : ∀ n : ℤ, (n : ℝ) ≠ φ) (X : C) :
    A.slice φ X ↔ IsZero X := by
  refine ⟨?_, Or.inl⟩
  rintro (hX | ⟨n, hn, -⟩)
  · exact hX
  · exact absurd hn (hφ n)

/-- A slice of `A` which holds a nonzero object has integer phase. -/
lemma exists_intCast_eq_of_slice {φ : ℝ} {X : C} (h : A.slice φ X) (hX : ¬ IsZero X) :
    ∃ n : ℤ, (n : ℝ) = φ :=
  (h.resolve_left hX).imp fun _ h ↦ h.1

/-- For an integer phase `n`, the slice `A.slice n` is `A` shifted by `n - 1`: an object `X` lies
in it exactly when `X⟦1 - n⟧ ∈ A`. -/
lemma slice_intCast [A.IsClosedUnderIsomorphisms] [A.ContainsZero] (n : ℤ) :
    A.slice n = A.shift (1 - n) := by
  ext X
  rw [prop_shift_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨n, rfl, h⟩⟩
  rintro (hX | ⟨m, hm, h⟩)
  · exact A.prop_of_isZero (IsZero.of_full_of_faithful_of_isZero (shiftFunctor C (-(1 - n))) _
      (hX.of_iso (shiftShiftNeg X (1 - n))))
  · obtain rfl : m = n := mod_cast hm
    exact h

/-- The slice of phase `1` of `A` is `A`. -/
@[simp]
lemma slice_one [A.IsClosedUnderIsomorphisms] [A.ContainsZero] : A.slice 1 = A := by
  rw [← Int.cast_one, slice_intCast, sub_self, shift_zero]

/-- The shift axiom of a slicing for the slices of `A`:
`X⟦1⟧ ∈ A.slice (φ + 1) ↔ X ∈ A.slice φ`. -/
lemma slice_shift_one_iff [A.IsClosedUnderIsomorphisms] (φ : ℝ) (X : C) :
    A.slice (φ + 1) (X⟦(1 : ℤ)⟧) ↔ A.slice φ X := by
  have hZ : IsZero (X⟦(1 : ℤ)⟧) ↔ IsZero X :=
    ⟨IsZero.of_full_of_faithful_of_isZero (shiftFunctor C (1 : ℤ)) X, fun h ↦
      IsZero.of_full_of_faithful_of_isZero (shiftFunctor C (-1 : ℤ)) _
        (h.of_iso (shiftShiftNeg X (1 : ℤ)))⟩
  refine or_congr hZ ⟨?_, ?_⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨n - 1, by push_cast; linarith, ?_⟩
    rwa [← prop_shift_iff A (1 - (n - 1)) X, ← A.shift_shift 1 (1 - n) _ (by lia), prop_shift_iff,
      prop_shift_iff]
  · rintro ⟨n, hn, h⟩
    refine ⟨n + 1, by push_cast; linarith, ?_⟩
    rwa [← prop_shift_iff A (1 - (n + 1)) (X⟦(1 : ℤ)⟧),
      ← prop_shift_iff (A.shift (1 - (n + 1))) 1 X, A.shift_shift 1 (1 - (n + 1)) (1 - n) (by lia),
      prop_shift_iff]

variable [HasZeroMorphisms C]

/-- Under Bridgeland's condition (a) on `A`, that `Hom(X⟦k₁⟧, Y⟦k₂⟧) = 0` for `X, Y ∈ A` and
integers `k₁ > k₂`, there are no nonzero morphisms from an object of a slice of `A` to an object of
a slice of smaller phase: the hom-vanishing axiom of a slicing. -/
lemma slice_hom_eq_zero
    (ha : ∀ ⦃k₁ k₂ : ℤ⦄, k₂ < k₁ → ∀ ⦃X Y : C⦄, A X → A Y → ∀ f : X⟦k₁⟧ ⟶ Y⟦k₂⟧, f = 0)
    ⦃φ₁ φ₂ : ℝ⦄ (h : φ₂ < φ₁) ⦃X Y : C⦄ (hX : A.slice φ₁ X) (hY : A.slice φ₂ Y) (f : X ⟶ Y) :
    f = 0 := by
  rcases hX with hX | ⟨n₁, rfl, hX⟩
  · exact hX.eq_of_src _ _
  rcases hY with hY | ⟨n₂, rfl, hY⟩
  · exact hY.eq_of_tgt _ _
  have := ha (k₁ := -(1 - n₁)) (k₂ := -(1 - n₂)) (by have : n₂ < n₁ := mod_cast h; lia) hX hY
    ((shiftShiftNeg X (1 - n₁)).hom ≫ f ≫ (shiftShiftNeg Y (1 - n₂)).inv)
  simpa using congrArg (fun g ↦ (shiftShiftNeg X (1 - n₁)).inv ≫ g ≫ (shiftShiftNeg Y (1 - n₂)).hom)
    this

end Slice

end CategoryTheory.ObjectProperty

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
  rw [← ofHeart_P A ha hb, ← interval_singleton]
  refine le_antisymm (fun X hX ↦ ?_)
    ((ofHeart A ha hb).interval_mono (singleton_subset_iff.2 hn))
  obtain ⟨F, hF⟩ := (ofHeart A ha hb).interval_iff.1 hX
  refine (ofHeart A ha hb).interval_iff.2 ⟨F, fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := A.exists_intCast_eq_of_slice
    (by simpa only [ofHeart_P] using F.mem_factor i) (F.not_isZero_factor i)
  have hmI := hF i
  rw [← hm] at hmI
  rw [mem_singleton_iff, ← hm, hI m hmI]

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

/-- For `A` containing the zero objects, the heart of the t-structure at `0` of
`TauCeti.Slicing.ofHeart A ha hb` is `A`: so `A` is the heart of a bounded t-structure. -/
theorem heart_tStructure_zero_ofHeart [A.ContainsZero] :
    ((ofHeart A ha hb).tStructure 0).heart = A := by
  rw [heart_tStructure_ofHeart, Int.floor_zero, zero_add, Int.cast_one, slice_one]

end TStructure

end TauCeti.Slicing
