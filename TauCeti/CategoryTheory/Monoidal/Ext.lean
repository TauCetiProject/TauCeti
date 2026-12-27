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

This is a separate file, and not part of `TauCeti.CategoryTheory.Monoidal.Category`, because several
thousand modules depend on that one.

## Main declarations

* `CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct_injective`: monoidal structures with the
  same data are equal.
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
