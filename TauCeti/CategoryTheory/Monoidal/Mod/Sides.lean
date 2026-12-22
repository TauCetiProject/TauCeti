/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided

/-!
# Left and right modules over a commutative monoid object

Let `A` be a commutative monoid object in a braided monoidal category `C`. As in
`TauCeti.CategoryTheory.Monoidal.Mod.OneSided`, right `A`-modules are objects of
`Mod Cᴹᵒᵖ (mop A)`. This file shows that the categories of left and of right `A`-modules are
equivalent. The equivalence is the identity on underlying objects and morphisms, and it relates a
left action `l : A ⊗ X ⟶ X` and a right action `r : X ⊗ A ⟶ X` by

```text
l = (β_ A X).hom ≫ r,      r = (β_ A X).inv ≫ l.
```

The braiding need not be symmetric, so the choice of crossing matters. Using `(β_ X A).inv` in
place of `(β_ A X).hom` gives another equivalence, and the two left actions obtained from a right
module agree exactly when the module is local in the sense of Kirillov and Ostrik.

## Main definitions

* `CategoryTheory.Mod.toRightMod`: a left module as a right module, acting by `(β_ A X).inv ≫ l`.
  This is the right action of `CategoryTheory.Mod.toBimod`.
* `CategoryTheory.Mod.ofRightMod`: a right module as a left module, acting by `(β_ A X).hom ≫ r`.
* `CategoryTheory.Mod.ofRightModToRightModIso` and `CategoryTheory.Mod.toRightModOfRightModIso`:
  the two round trips are isomorphic to the identity, by the identity of the underlying object.
* `CategoryTheory.Mod.rightModEquivalence`: the equivalence `Mod C A ≌ Mod Cᴹᵒᵖ (mop A)`.
* `CategoryTheory.Mod.toRightModForgetIso` and `CategoryTheory.Mod.ofRightModForgetIso`: both
  functors commute with the forgetful functors to `C`.

## References

* [A. Kirillov Jr., V. Ostrik, *On a q-analogue of the McKay correspondence and the ADE
  classification of sl₂ conformal field theories*](https://arxiv.org/abs/math/0101219),
  Definition 1.8
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite BraidedCategory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A]

/-- Regard a left module over a commutative monoid object as a right module, by moving the scalar
to the left through the inverse braiding. -/
abbrev toRightMod : Mod C A ⥤ Mod Cᴹᵒᵖ (mop A) :=
  toBimod ⋙ _root_.Bimod.toRightMod (Mon.mk A) (Mon.mk A)

@[simp]
theorem toRightMod_obj_X (M : Mod C A) : ((toRightMod A).obj M).X = mop M.X := (rfl)

/-- The right action on a left module is its left action after the inverse braiding. -/
@[simp]
theorem toRightMod_obj_smul_unmop (M : Mod C A) :
    ((toRightMod A).obj M).mod.smul.unmop = (β_ A M.X).inv ≫ M.mod.smul := (rfl)

-- Rewrite before `simp` unfolds the reducible functor, which would bypass this lemma.
@[simp↓]
theorem toRightMod_map_hom {M N : Mod C A} (f : M ⟶ N) :
    ((toRightMod A).map f).hom = f.hom.mop := (rfl)

/-- `mop A` is commutative for the reverse of the braiding of `Cᴹᵒᵖ`. -/
private theorem isCommMonObj_mop_reverseBraiding :
    letI := reverseBraiding Cᴹᵒᵖ
    IsCommMonObj (mop A) :=
  letI := reverseBraiding Cᴹᵒᵖ
  ⟨Quiver.Hom.unmop_inj (IsCommMonObj.mul_comm' A)⟩

/-- Regard a right module over a commutative monoid object as a left module, by moving the scalar
to the right through the braiding. -/
-- This is the right action of `Mod.toBimod` for the reverse braiding on `Cᴹᵒᵖ`, read in `C`: the
-- inverse of the reverse braiding is the braiding of `C`. The reverse braiding stays local.
abbrev ofRightMod : Mod Cᴹᵒᵖ (mop A) ⥤ Mod C A where
  obj M :=
    letI := reverseBraiding Cᴹᵒᵖ
    haveI : IsCommMonObj (mop A) := by exact isCommMonObj_mop_reverseBraiding A
    { X := unmop M.X
      mod :=
        { smul := (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop
          one_smul := Quiver.Hom.mop_inj (toBimod.obj M).actRight_one
          mul_smul := Quiver.Hom.mop_inj (toBimod.obj M).right_assoc } }
  map f :=
    letI := reverseBraiding Cᴹᵒᵖ
    haveI : IsCommMonObj (mop A) := by exact isCommMonObj_mop_reverseBraiding A
    Hom.mk' f.hom.unmop (Quiver.Hom.mop_inj (toBimod.map f).right_act_hom)

@[simp]
theorem ofRightMod_obj_X (M : Mod Cᴹᵒᵖ (mop A)) : ((ofRightMod A).obj M).X = unmop M.X := (rfl)

/-- The left action on a right module is its right action after the braiding. -/
@[simp]
theorem ofRightMod_obj_smul (M : Mod Cᴹᵒᵖ (mop A)) :
    ((ofRightMod A).obj M).mod.smul = (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop := (rfl)

-- Rewrite before `simp` unfolds the reducible functor, which would bypass this lemma.
@[simp↓]
theorem ofRightMod_map_hom {M N : Mod Cᴹᵒᵖ (mop A)} (f : M ⟶ N) :
    ((ofRightMod A).map f).hom = f.hom.unmop := (rfl)

/-- Turning a left module into a right module and back gives the original left module, because the
two crossings cancel. The comparison is the identity on the underlying object. -/
def ofRightModToRightModIso (M : Mod C A) : (ofRightMod A).obj ((toRightMod A).obj M) ≅ M :=
  isoOfSmulEq _ _ ((β_ A M.X).hom_inv_id_assoc M.mod.smul)

@[simp]
theorem ofRightModToRightModIso_hom_hom (M : Mod C A) :
    (ofRightModToRightModIso A M).hom.hom = 𝟙 M.X := isoOfSmulEq_hom_hom _ _ _

@[simp]
theorem ofRightModToRightModIso_inv_hom (M : Mod C A) :
    (ofRightModToRightModIso A M).inv.hom = 𝟙 M.X := isoOfSmulEq_inv_hom _ _ _

/-- Turning a right module into a left module and back gives the original right module, because the
two crossings cancel. The comparison is the identity on the underlying object. -/
def toRightModOfRightModIso (M : Mod Cᴹᵒᵖ (mop A)) :
    (toRightMod A).obj ((ofRightMod A).obj M) ≅ M :=
  isoOfSmulEq _ _
    (Quiver.Hom.unmop_inj ((β_ A (unmop M.X)).inv_hom_id_assoc M.mod.smul.unmop))

@[simp]
theorem toRightModOfRightModIso_hom_hom (M : Mod Cᴹᵒᵖ (mop A)) :
    (toRightModOfRightModIso A M).hom.hom = 𝟙 M.X := isoOfSmulEq_hom_hom _ _ _

@[simp]
theorem toRightModOfRightModIso_inv_hom (M : Mod Cᴹᵒᵖ (mop A)) :
    (toRightModOfRightModIso A M).inv.hom = 𝟙 M.X := isoOfSmulEq_inv_hom _ _ _

/-- Left and right modules over a commutative monoid object in a braided monoidal category are
equivalent, by the identity on underlying objects and morphisms. The right action `r` and the left
action `l` on `X` correspond by `l = (β_ A X).hom ≫ r`. -/
@[expose] def rightModEquivalence : Mod C A ≌ Mod Cᴹᵒᵖ (mop A) where
  functor := toRightMod A
  inverse := ofRightMod A
  unitIso := NatIso.ofComponents (fun M ↦ (ofRightModToRightModIso A M).symm)
    (fun f ↦ by ext; simp)
  counitIso := NatIso.ofComponents (toRightModOfRightModIso A) (fun f ↦ by ext; simp)
  functor_unitIso_comp M := by ext; simp

@[simp]
theorem rightModEquivalence_functor : (rightModEquivalence A).functor = toRightMod A := rfl

@[simp]
theorem rightModEquivalence_inverse : (rightModEquivalence A).inverse = ofRightMod A := rfl

@[simp]
theorem rightModEquivalence_unitIso_hom_app_hom (M : Mod C A) :
    ((rightModEquivalence A).unitIso.hom.app M).hom = 𝟙 M.X := ofRightModToRightModIso_inv_hom A M

@[simp]
theorem rightModEquivalence_unitIso_inv_app_hom (M : Mod C A) :
    ((rightModEquivalence A).unitIso.inv.app M).hom = 𝟙 M.X := ofRightModToRightModIso_hom_hom A M

@[simp]
theorem rightModEquivalence_counitIso_hom_app_hom (M : Mod Cᴹᵒᵖ (mop A)) :
    ((rightModEquivalence A).counitIso.hom.app M).hom = 𝟙 M.X := toRightModOfRightModIso_hom_hom A M

@[simp]
theorem rightModEquivalence_counitIso_inv_app_hom (M : Mod Cᴹᵒᵖ (mop A)) :
    ((rightModEquivalence A).counitIso.inv.app M).hom = 𝟙 M.X := toRightModOfRightModIso_inv_hom A M

/-- Regarding a left module as a right module does not change the underlying object. -/
def toRightModForgetIso :
    toRightMod A ⋙ forget (mop A) ⋙ unmopFunctor C ≅ forget A :=
  Iso.refl _

@[simp]
theorem toRightModForgetIso_hom_app (M : Mod C A) :
    (toRightModForgetIso A).hom.app M = 𝟙 M.X := (rfl)

@[simp]
theorem toRightModForgetIso_inv_app (M : Mod C A) :
    (toRightModForgetIso A).inv.app M = 𝟙 M.X := (rfl)

/-- Regarding a right module as a left module does not change the underlying object. -/
def ofRightModForgetIso :
    ofRightMod A ⋙ forget A ≅ forget (mop A) ⋙ unmopFunctor C :=
  Iso.refl _

@[simp]
theorem ofRightModForgetIso_hom_app (M : Mod Cᴹᵒᵖ (mop A)) :
    (ofRightModForgetIso A).hom.app M = 𝟙 (unmop M.X) := (rfl)

@[simp]
theorem ofRightModForgetIso_inv_app (M : Mod Cᴹᵒᵖ (mop A)) :
    (ofRightModForgetIso A).inv.app M = 𝟙 (unmop M.X) := (rfl)

end CategoryTheory.Mod
