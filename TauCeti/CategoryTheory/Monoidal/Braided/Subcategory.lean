/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.FullyFaithful
public import TauCeti.CategoryTheory.Monoidal.Rigid.ClosedUnderDuals

/-!
# Full monoidal subcategories of balanced and ribbon categories

Let `P` be a property of the objects of a braided monoidal category `C` that holds for the unit and
is closed under tensor products. If `C` is balanced, then the full subcategory on `P` is balanced,
with the twists of `C`. If `C` is ribbon and `P` is closed under duals, then the full subcategory is
ribbon, with the duals of `C`.

## Main definitions

* `CategoryTheory.ObjectProperty.balancedFullSubcategory`: the full subcategory is balanced.

## Main results

* `CategoryTheory.ObjectProperty.ribbonFullSubcategory`: a full monoidal subcategory of a ribbon
  category is ribbon, if it is closed under duals.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]
  [BraidedCategory C] [BalancedCategory C]

/-- **A full monoidal subcategory of a balanced category is balanced**, with the ambient twists. -/
noncomputable instance balancedFullSubcategory : BalancedCategory P.FullSubcategory :=
  P.ι.balancedCategoryOfFullyFaithful

/-- The inclusion of a full monoidal subcategory of a balanced category is balanced. -/
instance isBalanced_ι : P.ι.IsBalanced :=
  P.ι.isBalanced_balancedCategoryOfFullyFaithful

/-- The twist of a full monoidal subcategory is the ambient one. -/
@[simp]
theorem twist_hom_app_hom (X : P.FullSubcategory) :
    (BalancedCategory.twist.hom.app X).hom = BalancedCategory.twist.hom.app X.obj :=
  Functor.IsBalanced.map_twist_hom_app (F := P.ι) X

/-- The inverse twist of a full monoidal subcategory is the ambient one. -/
@[simp]
theorem twist_inv_app_hom (X : P.FullSubcategory) :
    (BalancedCategory.twist.inv.app X).hom = BalancedCategory.twist.inv.app X.obj :=
  P.ι.map_twist_inv_app X

/-- **A full monoidal subcategory of a ribbon category closed under duals is ribbon.** -/
instance ribbonFullSubcategory [RigidCategory C] [RibbonCategory C] [P.IsClosedUnderRightDuals]
    [P.IsClosedUnderLeftDuals] : RibbonCategory P.FullSubcategory :=
  P.ι.ribbonCategory_of_faithful

end CategoryTheory.ObjectProperty
