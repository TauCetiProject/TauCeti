/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The full monoidal subcategory of all objects

The property that holds for every object of a monoidal category is monoidal, so the full
subcategory of all objects is a monoidal category. A result proved for full monoidal subcategories
then applies to the whole category.

## Main declarations

* `CategoryTheory.ObjectProperty.isMonoidal_top`: the property `⊤` is monoidal.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The property that holds for every object of a monoidal category is monoidal. -/
instance isMonoidal_top : (⊤ : ObjectProperty C).IsMonoidal where
  prop_unit := trivial
  prop_tensor _ _ _ _ := trivial

end CategoryTheory.ObjectProperty
