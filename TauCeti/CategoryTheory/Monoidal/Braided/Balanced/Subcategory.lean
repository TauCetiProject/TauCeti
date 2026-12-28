/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Functor

/-!
# Full monoidal subcategories of balanced categories

Let `P` be a property of the objects of a balanced monoidal category `C` that holds for the unit and
is closed under tensor products. Then the full subcategory on `P` is balanced, with the twists of
`C`, and its inclusion is a balanced functor.

## Main definitions

* `CategoryTheory.ObjectProperty.fullBalancedSubcategory`: the full subcategory is balanced.

## Main results

* `CategoryTheory.ObjectProperty.isBalanced_ι`: the inclusion is balanced.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]
  [BraidedCategory C] [BalancedCategory C]

/-- **A full monoidal subcategory of a balanced category is balanced**, with the ambient twists. -/
noncomputable instance fullBalancedSubcategory : BalancedCategory P.FullSubcategory :=
  P.ι.balancedCategoryOfFullyFaithful

/-- The inclusion of a full monoidal subcategory of a balanced category is balanced. -/
instance isBalanced_ι : P.ι.IsBalanced :=
  P.ι.isBalanced_balancedCategoryOfFullyFaithful

/-- The twist of a full monoidal subcategory is the ambient one. -/
@[simp]
theorem twist_hom_app_hom (X : P.FullSubcategory) :
    (BalancedCategory.twist.hom.app X).hom = BalancedCategory.twist.hom.app X.obj := by
  simpa only [ι_map, ι_obj] using Functor.IsBalanced.map_twist_hom_app (F := P.ι) X

/-- The inverse twist of a full monoidal subcategory is the ambient one. -/
@[simp]
theorem twist_inv_app_hom (X : P.FullSubcategory) :
    (BalancedCategory.twist.inv.app X).hom = BalancedCategory.twist.inv.app X.obj := by
  simpa only [ι_map, ι_obj] using P.ι.map_twist_inv_app X

end CategoryTheory.ObjectProperty
