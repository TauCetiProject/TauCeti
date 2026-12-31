/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Functor
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Basic
public import TauCeti.CategoryTheory.Quotient.Braided
public import TauCeti.CategoryTheory.Quotient.Rigid

/-!
# Balanced and ribbon quotients by monoidal relations

The twist of a balanced category descends to its quotient by any monoidal relation, with the
descended braiding: its components are the classes of the original components. If the category is
ribbon, then so is the quotient, for the descended duals. This applies to quotients by tensor
ideals, in particular to the quotient of a preadditive ribbon category with biadditive tensor
product by its negligible morphisms.

The construction follows the one for pivotal structures in
`TauCeti.CategoryTheory.Quotient.Pivotal`, namely `CategoryTheory.Quotient.instPivotalCategory` and
`CategoryTheory.Quotient.isPivotal_lift`.

## Main definitions

* `CategoryTheory.Quotient.instBalancedCategory`: the balanced structure of the quotient.

## Main results

* `CategoryTheory.Quotient.isBalanced_functor` and `CategoryTheory.Quotient.isBalanced_lift`: the
  quotient functor is balanced, and a balanced functor that identifies related morphisms factors
  through the quotient as a balanced functor.
* `CategoryTheory.Quotient.instRibbonCategory`: the quotient of a ribbon category is ribbon.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.10
-/

public section

universe v u

namespace CategoryTheory.Quotient

open MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {r : HomRel C} [r.IsMonoidal]
  [BraidedCategory C] [BalancedCategory C]

/-- A balanced structure descends through any monoidal relation: the components of the twist are the
classes of the original components. -/
noncomputable instance instBalancedCategory : BalancedCategory (Quotient r) where
  twist := natIsoLift r (Functor.isoWhiskerRight (BalancedCategory.twist (C := C)) (functor r))
  twist_tensor X Y := by
    rw [braiding_hom, braiding_hom]
    -- The components of the lifted isomorphism are definitionally the classes of the original
    -- components, and `(X ⊗ Y).as` is definitionally `X.as ⊗ Y.as`. Term congruence keeps these
    -- endpoints together while the quotient functor is distributed over the composite.
    exact ((congrArg (functor r).map (BalancedCategory.twist_tensor X.as Y.as)).trans
      ((functor r).map_comp _ _)).trans
        (congrArg₂ (· ≫ ·) (map_tensorHom_map _ _).symm ((functor r).map_comp _ _))

/-- Each component of the descended twist is the class of the original component. -/
theorem twist_hom_app (X : Quotient r) :
    BalancedCategory.twist.hom.app X = (functor r).map (BalancedCategory.twist.hom.app X.as) :=
  (rfl)

/-- Each component of the inverse of the descended twist is the class of the original component. -/
theorem twist_inv_app (X : Quotient r) :
    BalancedCategory.twist.inv.app X = (functor r).map (BalancedCategory.twist.inv.app X.as) :=
  (rfl)

/-- The quotient functor preserves the twist. -/
instance isBalanced_functor : (functor r).IsBalanced where
  map_twist_hom_app X := (twist_hom_app ((functor r).obj X)).symm

/-- A balanced functor identifying related morphisms factors through the quotient as a balanced
functor. -/
instance isBalanced_lift {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    [BalancedCategory D] (F : C ⥤ D) [F.Braided] [F.IsBalanced]
    (H : ∀ (X Y : C) (f g : X ⟶ Y), r f g → F.map f = F.map g) :
    (lift r F H).IsBalanced where
  map_twist_hom_app X := by
    rw [twist_hom_app, lift_map_functor_map]
    -- The lift sends `X` definitionally to `F.obj X.as`.
    exact Functor.IsBalanced.map_twist_hom_app (F := F) X.as

/-- The quotient of a ribbon category by a monoidal relation is ribbon. -/
instance instRibbonCategory [RigidCategory C] [RibbonCategory C] : RibbonCategory (Quotient r) where
  twist_rightDual X := by
    rw [twist_hom_app, twist_hom_app]
    -- The underlying object `(Xᘁ).as` is definitionally `(X.as)ᘁ`, as in `rightDual_eq`. Rewriting
    -- with `rightDual_eq` is not possible, since the endpoints of the twist component depend on it.
    exact (congrArg (functor r).map (RibbonCategory.twist_rightDual X.as)).trans
      (rightAdjointMate_map _).symm

end CategoryTheory.Quotient
