/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.Tactic.Linarith
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The phase slices of a property of objects

Let `A` be a property of objects of a category `C` with a shift by `ℤ` (`[HasShift C ℤ]`). Its
*slices* are the properties of objects `A.slice φ` indexed by real phases `φ`: for an integer `n`
the slice `A.slice n` is made of the objects `X` with `X⟦1 - n⟧ ∈ A` together with the zero
objects, and the slices of non-integer phases consist of the zero objects. For `A` closed under
isomorphisms and containing the zero objects (`[A.IsClosedUnderIsomorphisms] [A.ContainsZero]`),
the slice `A.slice n` is `A` shifted by `n - 1` and `A` is the slice of phase `1`, matching the
convention that the objects of the heart of a stability condition have phases in `(0, 1]`.

The slices of an isomorphism-closed `A` satisfy the shift axiom of a slicing, and under
Bridgeland's condition (a) of Lemma 3.2, that `Hom(X⟦k₁⟧, Y⟦k₂⟧) = 0` for `X, Y ∈ A` and integers
`k₁ > k₂`, its hom-vanishing axiom. They are the slices of the slicing `TauCeti.Slicing.ofHeart`
of Lemma 3.2, and the slices of the heart of a bounded t-structure are the slices of its slicing
(`CategoryTheory.Triangulated.TStructure.slicing`).

## Main definitions

* `CategoryTheory.ObjectProperty.slice`: the phase slices of a property of objects.

## Main results

* `CategoryTheory.ObjectProperty.slice_intCast_iff`: the slice of an integer phase `n` is made of
  the zero objects and the objects `X` with `X⟦1 - n⟧ ∈ A`.
* `CategoryTheory.ObjectProperty.slice_intCast`, `CategoryTheory.ObjectProperty.slice_one`: for
  `[A.IsClosedUnderIsomorphisms] [A.ContainsZero]`, the slice of an integer phase `n` is `A`
  shifted by `n - 1`, and the slice of phase `1` is `A`.
* `CategoryTheory.ObjectProperty.slice_iff_isZero`: the slices of non-integer phases consist of
  the zero objects.
* `CategoryTheory.ObjectProperty.slice_shift_one_iff`: the shift axiom of a slicing, for
  `[A.IsClosedUnderIsomorphisms]`.
* `CategoryTheory.ObjectProperty.slice_hom_eq_zero`: the hom-vanishing axiom of a slicing, under
  condition (a).

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 3.2.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits ZeroObject

variable {C : Type*} [Category* C] [HasShift C ℤ] (A : ObjectProperty C)

/-- The phase slices of a property of objects `A`, indexed by real phases. For an integer `n`,
`A.slice n` is made of the objects `X` with `X⟦1 - n⟧ ∈ A` together with the zero objects
(`slice_intCast_iff`); when `A` is closed under isomorphisms and contains the zero objects this
is `A` shifted by `n - 1` (`slice_intCast`), and `A` itself for `n = 1` (`slice_one`). For a phase
that is not an integer it consists of the zero objects (`slice_iff_isZero`). -/
def slice (φ : ℝ) : ObjectProperty C :=
  fun X ↦ IsZero X ∨ ∃ n : ℤ, (n : ℝ) = φ ∧ A (X⟦1 - n⟧)

/-- An object lies in `A.slice φ` when it is zero, or when `φ` is an integer `n` and
`X⟦1 - n⟧ ∈ A`. -/
lemma slice_def (φ : ℝ) (X : C) :
    A.slice φ X ↔ IsZero X ∨ ∃ n : ℤ, (n : ℝ) = φ ∧ A (X⟦1 - n⟧) :=
  Iff.rfl

/-- The slices of an isomorphism-closed property of objects are closed under isomorphisms. -/
instance [A.IsClosedUnderIsomorphisms] (φ : ℝ) : (A.slice φ).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [slice_def] at h ⊢
    rcases h with hX | ⟨n, hn, h⟩
    · exact Or.inl (hX.of_iso e.symm)
    · exact Or.inr ⟨n, hn, A.prop_of_iso ((shiftFunctor C (1 - n)).mapIso e) h⟩

/-- Each slice contains the zero objects, in a category with a zero object. -/
instance [HasZeroObject C] (φ : ℝ) : (A.slice φ).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, Or.inl (isZero_zero C)⟩

/-- A slice of `A` which holds a nonzero object has integer phase. -/
lemma exists_intCast_eq_of_slice {φ : ℝ} {X : C} (h : A.slice φ X) (hX : ¬ IsZero X) :
    ∃ n : ℤ, (n : ℝ) = φ :=
  (((A.slice_def φ X).1 h).resolve_left hX).imp fun _ h ↦ h.1

/-- A slice of `A` of a phase that is not an integer consists of the zero objects. -/
lemma slice_iff_isZero {φ : ℝ} (hφ : ∀ n : ℤ, (n : ℝ) ≠ φ) (X : C) :
    A.slice φ X ↔ IsZero X :=
  ⟨fun h ↦ by_contra fun hX ↦ (A.exists_intCast_eq_of_slice h hX).elim hφ, Or.inl⟩

/-- For an integer phase `n`, an object `X` lies in `A.slice n` exactly when it is zero or
`X⟦1 - n⟧ ∈ A`. -/
lemma slice_intCast_iff (n : ℤ) (X : C) : A.slice n X ↔ IsZero X ∨ A (X⟦1 - n⟧) := by
  rw [slice_def]
  refine or_congr Iff.rfl ⟨?_, fun h ↦ ⟨n, rfl, h⟩⟩
  rintro ⟨m, hm, h⟩
  obtain rfl : m = n := mod_cast hm
  exact h

/-- For `A` closed under isomorphisms and containing the zero objects, the slice `A.slice n` of an
integer phase `n` is `A` shifted by `n - 1`: an object `X` lies in it exactly when
`X⟦1 - n⟧ ∈ A`. -/
lemma slice_intCast [A.IsClosedUnderIsomorphisms] [A.ContainsZero] (n : ℤ) :
    A.slice n = A.shift (1 - n) := by
  ext X
  rw [slice_intCast_iff, prop_shift_iff]
  exact or_iff_right_of_imp fun hX ↦
    A.prop_of_isZero (((shiftFunctor C (1 - n)).isZero_obj_iff_of_isEquivalence X).2 hX)

/-- For `A` closed under isomorphisms and containing the zero objects, the slice of phase `1` of
`A` is `A`. -/
@[simp]
lemma slice_one [A.IsClosedUnderIsomorphisms] [A.ContainsZero] : A.slice 1 = A := by
  rw [← Int.cast_one, slice_intCast, sub_self, shift_zero]

/-- The shift axiom of a slicing for the slices of an isomorphism-closed `A`:
`X⟦1⟧ ∈ A.slice (φ + 1) ↔ X ∈ A.slice φ`. -/
lemma slice_shift_one_iff [A.IsClosedUnderIsomorphisms] (φ : ℝ) (X : C) :
    A.slice (φ + 1) (X⟦(1 : ℤ)⟧) ↔ A.slice φ X := by
  rw [slice_def, slice_def]
  refine or_congr ((shiftFunctor C (1 : ℤ)).isZero_obj_iff_of_isEquivalence X) ⟨?_, ?_⟩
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
  rw [slice_def] at hX hY
  rcases hX with hX | ⟨n₁, rfl, hX⟩
  · exact hX.eq_of_src _ _
  rcases hY with hY | ⟨n₂, rfl, hY⟩
  · exact hY.eq_of_tgt _ _
  have := ha (k₁ := -(1 - n₁)) (k₂ := -(1 - n₂)) (by have : n₂ < n₁ := mod_cast h; lia) hX hY
    ((shiftShiftNeg X (1 - n₁)).hom ≫ f ≫ (shiftShiftNeg Y (1 - n₂)).inv)
  simpa using congrArg (fun g ↦ (shiftShiftNeg X (1 - n₁)).inv ≫ g ≫ (shiftShiftNeg Y (1 - n₂)).hom)
    this

end CategoryTheory.ObjectProperty
