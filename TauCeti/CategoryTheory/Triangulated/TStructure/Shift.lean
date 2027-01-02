/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import TauCeti.CategoryTheory.Triangulated.TStructure.Comparison

/-!
# Shifts of a t-structure

Let `t` be a t-structure on a pretriangulated category and let `a : ℤ`. The shift `t.shift a` is the
t-structure for which an object `X` is `≤ n` (resp. `≥ n`) if and only if `X⟦a⟧` is `≤ n`
(resp. `≥ n`) for `t`, that is, if and only if `X` is `≤ a + n` (resp. `≥ a + n`) for `t`. This is
the convention of Mathlib's `CategoryTheory.ObjectProperty.shift`: the heart of `t.shift a` is
`t.heart.shift a`, the class of the objects `X` with `X⟦a⟧` in the heart of `t`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.shift`: the shift of a t-structure.

## Main results

* `CategoryTheory.Triangulated.TStructure.shift_le_eq` and
  `CategoryTheory.Triangulated.TStructure.shift_ge_eq`: the aisles and the coaisles of `t.shift a`.
* `CategoryTheory.Triangulated.TStructure.shift_isLE_iff` and
  `CategoryTheory.Triangulated.TStructure.shift_isGE_iff`: the bounds for `t.shift a`.
* `CategoryTheory.Triangulated.TStructure.heart_shift`: the heart of `t.shift a`.
* `CategoryTheory.Triangulated.TStructure.bounded_shift`: `t.shift a` and `t` have the same bounded
  objects.
* `CategoryTheory.Triangulated.TStructure.shift_zero` and
  `CategoryTheory.Triangulated.TStructure.shift_shift`: shifts by `0` and by a sum.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The shift of a t-structure `t` by `a : ℤ`: an object is `≤ n` (resp. `≥ n`) for `t.shift a` if
and only if it is `≤ a + n` (resp. `≥ a + n`) for `t`. -/
def shift (a : ℤ) : TStructure C where
  le n := t.le (a + n)
  ge n := t.ge (a + n)
  le_shift n b n' h := t.le_shift _ b _ (by lia)
  ge_shift n b n' h := t.ge_shift _ b _ (by lia)
  zero' _ _ f hX hY := t.zero_of_isLE_of_isGE f (a + 0) (a + 1) (by lia) ⟨hX⟩ ⟨hY⟩
  le_zero_le := t.le_monotone (by lia)
  ge_one_le := t.ge_antitone (by lia)
  exists_triangle_zero_one A := t.exists_triangle A (a + 0) (a + 1) (by lia)

/-- The aisle `≤ n` of `t.shift a` is the aisle `≤ a + n` of `t`. -/
@[simp]
lemma shift_le_eq (a n : ℤ) : (t.shift a).le n = t.le (a + n) :=
  (rfl)

/-- The coaisle `≥ n` of `t.shift a` is the coaisle `≥ a + n` of `t`. -/
@[simp]
lemma shift_ge_eq (a n : ℤ) : (t.shift a).ge n = t.ge (a + n) :=
  (rfl)

/-- An object is `≤ n` for `t.shift a` if and only if it is `≤ a + n` for `t`. -/
@[simp]
lemma shift_isLE_iff (a : ℤ) (X : C) (n : ℤ) : (t.shift a).IsLE X n ↔ t.IsLE X (a + n) := by
  simp [← le_iff_isLE]

/-- An object is `≥ n` for `t.shift a` if and only if it is `≥ a + n` for `t`. -/
@[simp]
lemma shift_isGE_iff (a : ℤ) (X : C) (n : ℤ) : (t.shift a).IsGE X n ↔ t.IsGE X (a + n) := by
  simp [← ge_iff_isGE]

/-- The heart of `t.shift a` consists of the objects `X` for which `X⟦a⟧` is in the heart of `t`. -/
@[simp]
lemma heart_shift (a : ℤ) : (t.shift a).heart = t.heart.shift a := by
  ext X
  simp [ObjectProperty.prop_shift_iff, mem_heart_iff, t.isLE_shift_iff X a a 0,
    t.isGE_shift_iff X a a 0]

/-- An object is bounded for `t.shift a` if and only if it is bounded for `t`. -/
@[simp]
lemma bounded_shift (a : ℤ) : (t.shift a).bounded = t.bounded := by
  ext X
  refine ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨⟨a + m, ?_⟩, ⟨a + n, ?_⟩⟩,
    fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨⟨m - a, ?_⟩, ⟨n - a, ?_⟩⟩⟩
  · simpa using hm
  · simpa using hn
  · simpa using hm
  · simpa using hn

/-- The shift of a t-structure by `0` is the t-structure itself. -/
@[simp]
lemma shift_zero : t.shift 0 = t := by
  ext n X <;> simp

/-- Shifting a t-structure by `a` and then by `b` is shifting it by `a + b`. -/
@[simp]
lemma shift_shift (a b : ℤ) : (t.shift a).shift b = t.shift (a + b) := by
  ext n X <;> simp [add_assoc]

end CategoryTheory.Triangulated.TStructure
