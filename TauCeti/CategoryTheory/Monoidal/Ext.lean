/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Equality of monoidal structures

A monoidal structure on a category is determined by its data, that is by the tensor product, the
unit object, the associator and the unitors, since the other fields are propositions.

This compares two monoidal structures on the same category by their data only. An example is the
structure obtained by twisting the associator of a monoidal category and then undoing the twist: its
tensor product, unit object and unitors are the original ones, so it is the original structure as
soon as the associators agree.

## Main declarations

* `CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct_injective`: monoidal structures with the
  same data are equal.
* `CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct_inj`: the same as an equivalence.
-/

public section

namespace CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C]

/-- Monoidal structures on a category with the same data are equal, since the other fields are
propositions. -/
theorem toMonoidalCategoryStruct_injective :
    Function.Injective fun M : MonoidalCategory C ↦ M.toMonoidalCategoryStruct := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

/-- Two monoidal structures on a category are equal if and only if they have the same data. -/
theorem toMonoidalCategoryStruct_inj {M M' : MonoidalCategory C} :
    M.toMonoidalCategoryStruct = M'.toMonoidalCategoryStruct ↔ M = M' :=
  toMonoidalCategoryStruct_injective.eq_iff

end CategoryTheory.MonoidalCategory
