/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The braiding of a full monoidal subcategory

Mathlib's `CategoryTheory.ObjectProperty.fullBraidedSubcategory` restricts a braiding on a monoidal
category to a full monoidal subcategory. This file records that the restricted braiding is the
original one on underlying objects.

## Main statements

* `CategoryTheory.ObjectProperty.fullBraidedSubcategory_braiding_hom_hom`: the morphism underlying
  the braiding of the subcategory is the braiding of the ambient category.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal]

/-- The morphism underlying the braiding of a full monoidal subcategory is the braiding of the
ambient category. The braiding `B` is an explicit argument, so that the statement also applies to a
braiding that is not an instance. Not a simp lemma: it would rewrite the braiding of every full
braided subcategory before the simp lemmas specific to that subcategory, such as
`FGModuleCat.braiding_hom_hom_hom`, apply. -/
theorem fullBraidedSubcategory_braiding_hom_hom (B : BraidedCategory C) (X Y : P.FullSubcategory) :
    (P.fullBraidedSubcategory.braiding X Y).hom.hom = (B.braiding X.obj Y.obj).hom := (rfl)

end CategoryTheory.ObjectProperty
