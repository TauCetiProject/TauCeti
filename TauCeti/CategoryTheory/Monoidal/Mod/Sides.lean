/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

theorem toRightMod_map_hom {M N : Mod C A} (f : M ⟶ N) :
    ((toRightMod A).map f).hom = f.hom.mop := (rfl)

omit [IsCommMonObj A] [BraidedCategory C] in
/-- Associativity of a right module, read in `C`. -/
private theorem whiskerLeft_mul_smul_unmop (M : Mod Cᴹᵒᵖ (mop A)) :
    unmop M.X ◁ μ[A] ≫ M.mod.smul.unmop =
      (α_ (unmop M.X) A A).inv ≫ M.mod.smul.unmop ▷ A ≫ M.mod.smul.unmop :=
  ((_root_.Bimod.ofRightMod (Mon.mk A)).obj M).right_assoc

/-- Over a commutative monoid object, acting on the right by two scalars absorbs their braiding. -/
private theorem whiskerLeft_braiding_smul_smul_unmop (M : Mod Cᴹᵒᵖ (mop A)) :
    unmop M.X ◁ (β_ A A).hom ≫ (α_ (unmop M.X) A A).inv ≫
        M.mod.smul.unmop ▷ A ≫ M.mod.smul.unmop =
      (α_ (unmop M.X) A A).inv ≫ M.mod.smul.unmop ▷ A ≫ M.mod.smul.unmop := by
  rw [← whiskerLeft_mul_smul_unmop, ← whiskerLeft_comp_assoc, IsCommMonObj.mul_comm]

/-- Regard a right module over a commutative monoid object as a left module, by moving the scalar
to the right through the braiding. -/
abbrev ofRightMod : Mod Cᴹᵒᵖ (mop A) ⥤ Mod C A where
  obj M :=
    { X := unmop M.X
      mod :=
        { smul := (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop
          one_smul := by
            have h : unmop M.X ◁ η[A] ≫ M.mod.smul.unmop = (ρ_ (unmop M.X)).hom :=
              ((_root_.Bimod.ofRightMod (Mon.mk A)).obj M).actRight_one
            simp [h]
          mul_smul := by
            dsimp
            rw [braiding_naturality_left_assoc, whiskerLeft_mul_smul_unmop, whiskerLeft_comp,
              Category.assoc, braiding_naturality_right_assoc, braiding_tensor_left_hom,
              braiding_tensor_right_hom]
            simp only [Category.assoc, Iso.hom_inv_id_assoc,
              whiskerLeft_braiding_smul_smul_unmop] } }
  map {M N} f := Hom.mk' f.hom.unmop (by
    have h : M.mod.smul.unmop ≫ f.hom.unmop = f.hom.unmop ▷ A ≫ N.mod.smul.unmop :=
      congrArg Quiver.Hom.unmop f.isModHom.smul_hom
    -- Unfold the two left actions just defined.
    change ((β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop) ≫ f.hom.unmop =
      A ◁ f.hom.unmop ≫ (β_ A (unmop N.X)).hom ≫ N.mod.smul.unmop
    rw [Category.assoc, h, braiding_naturality_right_assoc])

@[simp]
theorem ofRightMod_obj_X (M : Mod Cᴹᵒᵖ (mop A)) : ((ofRightMod A).obj M).X = unmop M.X := (rfl)

/-- The left action on a right module is its right action after the braiding. -/
@[simp]
theorem ofRightMod_obj_smul (M : Mod Cᴹᵒᵖ (mop A)) :
    ((ofRightMod A).obj M).mod.smul = (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop := (rfl)

theorem ofRightMod_map_hom {M N : Mod Cᴹᵒᵖ (mop A)} (f : M ⟶ N) :
    ((ofRightMod A).map f).hom = f.hom.unmop := (rfl)

/-- Left and right modules over a commutative monoid object in a braided monoidal category are
equivalent, by the identity on underlying objects and morphisms. The right action `r` and the left
action `l` on `X` correspond by `l = (β_ A X).hom ≫ r`. -/
@[expose] def rightModEquivalence : Mod C A ≌ Mod Cᴹᵒᵖ (mop A) where
  functor := toRightMod A
  inverse := ofRightMod A
  -- All components are identities; their linearity says that the two crossings cancel.
  unitIso := NatIso.ofComponents
    (fun M ↦
      { hom := Hom.mk' (𝟙 M.X) (by
          change M.mod.smul ≫ 𝟙 M.X =
            A ◁ 𝟙 M.X ≫ (β_ A M.X).hom ≫ (β_ A M.X).inv ≫ M.mod.smul
          simp)
        inv := Hom.mk' (𝟙 M.X) (by
          change ((β_ A M.X).hom ≫ (β_ A M.X).inv ≫ M.mod.smul) ≫ 𝟙 M.X =
            A ◁ 𝟙 M.X ≫ M.mod.smul
          simp)
        hom_inv_id := by ext; exact Category.comp_id _
        inv_hom_id := by ext; exact Category.comp_id _ })
    (fun f ↦ by ext; exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  counitIso := NatIso.ofComponents
    (fun M ↦
      { hom := Hom.mk' (𝟙 M.X) (Quiver.Hom.unmop_inj (by
          change ((β_ A (unmop M.X)).inv ≫ (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop) ≫
            𝟙 (unmop M.X) = 𝟙 (unmop M.X) ▷ A ≫ M.mod.smul.unmop
          simp))
        inv := Hom.mk' (𝟙 M.X) (Quiver.Hom.unmop_inj (by
          change M.mod.smul.unmop ≫ 𝟙 (unmop M.X) = 𝟙 (unmop M.X) ▷ A ≫
            (β_ A (unmop M.X)).inv ≫ (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop
          simp))
        hom_inv_id := by ext; exact Category.comp_id _
        inv_hom_id := by ext; exact Category.comp_id _ })
    (fun f ↦ by ext; exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  functor_unitIso_comp M := by ext; exact Category.comp_id (𝟙 (mop M.X))

@[simp]
theorem rightModEquivalence_functor : (rightModEquivalence A).functor = toRightMod A := rfl

@[simp]
theorem rightModEquivalence_inverse : (rightModEquivalence A).inverse = ofRightMod A := rfl

@[simp]
theorem rightModEquivalence_unitIso_hom_app_hom (M : Mod C A) :
    ((rightModEquivalence A).unitIso.hom.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem rightModEquivalence_unitIso_inv_app_hom (M : Mod C A) :
    ((rightModEquivalence A).unitIso.inv.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem rightModEquivalence_counitIso_hom_app_hom (M : Mod Cᴹᵒᵖ (mop A)) :
    ((rightModEquivalence A).counitIso.hom.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem rightModEquivalence_counitIso_inv_app_hom (M : Mod Cᴹᵒᵖ (mop A)) :
    ((rightModEquivalence A).counitIso.inv.app M).hom = 𝟙 M.X := (rfl)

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
