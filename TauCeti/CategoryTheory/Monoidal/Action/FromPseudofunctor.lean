/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Monoidal left actions from arbitrary pseudofunctors

AI assistance: aided by Muse Spark and Codex.

A pseudofunctor from `MonoidalSingleObj (Cᴹᵒᵖ)` to `Cat` gives a left action of `C` on
its value at the unique object. The hom functor supplies the action on objects and arbitrary
morphisms. The inverse unit and composition comparisons define a monoidal functor to reversed
endofunctors; the existing action constructor then gives the full native `MonoidalLeftAction`.
In particular, the action associator at `c`, `c'` is the original comparison at `mop c'`,
`mop c`, in the order required for a left action.

## Main declarations

* `actionEndFunctor` and `actionEndCoreMonoidal`: the monoidal endofunctor representation,
  with coherence derived from the given pseudofunctor.
* `actionOfPseudofunctor`: the resulting native monoidal left action.
* `actionOfPseudofunctor_obj`, `actionOfPseudofunctor_homLeft` and
  `actionOfPseudofunctor_homRight`: its object and arbitrary-morphism formulas.
* `actionOfPseudofunctor_assoc_hom`, `actionOfPseudofunctor_assoc_inv`,
  `actionOfPseudofunctor_unit_hom` and `actionOfPseudofunctor_unit_inv`: both directions
  of the chosen associator and unit comparisons.
-/
public section
noncomputable section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open MonoidalOpposite
universe v u vC uC
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable (P : Pseudofunctor (MonoidalSingleObj (Cᴹᵒᵖ)) Cat.{v, u})
local notation "s" => MonoidalSingleObj.star (Cᴹᵒᵖ)
attribute [local instance] endofunctorMonoidalCategory

/-- The actual hom functor, retaining every acting morphism, into reversed endofunctors. -/
@[expose] def actionEndFunctor : C ⥤ ((P.obj s) ⥤ (P.obj s))ᴹᵒᵖ where
  obj c := mop ((P.map (X := s) (Y := s) (mop c)).toFunctor)
  map f := Quiver.Hom.mop ((P.map₂ (a := s) (b := s) f.mop).toNatTrans)
  map_id c := by
    apply MonoidalOpposite.hom_ext
    exact congrArg Cat.Hom₂.toNatTrans (P.map₂_id (mop c))
  map_comp f g := by
    apply MonoidalOpposite.hom_ext
    exact congrArg Cat.Hom₂.toNatTrans (P.map₂_comp f.mop g.mop)

/-- The unit constraint is the actual inverse unit comparison of the pseudofunctor. -/
def actionEndUnitIso : 𝟙_ (((P.obj s) ⥤ (P.obj s))ᴹᵒᵖ) ≅ (actionEndFunctor P).obj (𝟙_ C) :=
  (Cat.Hom.toNatIso (P.mapId s)).symm.mop

/-- The tensor constraint is the actual inverse composition comparison, in the left-action order. -/
def actionEndTensorIso (c d : C) :
    (actionEndFunctor P).obj c ⊗ (actionEndFunctor P).obj d ≅
      (actionEndFunctor P).obj (c ⊗ d) :=
  (Cat.Hom.toNatIso (P.mapComp (mop d) (mop c))).symm.mop

/-- Actual comparison naturality in the first acting variable. -/
private theorem actionEndTensor_inv_natural_left {X Y : C} (f : X ⟶ Y) (X' : C) :
    (actionEndTensorIso P X X').inv ≫ (actionEndFunctor P).map f ▷
      (actionEndFunctor P).obj X' =
    (actionEndFunctor P).map (f ▷ X') ≫ (actionEndTensorIso P Y X').inv := by
  apply MonoidalOpposite.hom_ext
  exact
    congrArg Cat.Hom₂.toNatTrans
      (P.toOplax.mapComp_naturality_right (mop X') f.mop).symm

/-- Actual comparison naturality in the second acting variable. -/
private theorem actionEndTensor_inv_natural_right {X Y : C} (X' : C) (f : X ⟶ Y) :
    (actionEndTensorIso P X' X).inv ≫ (actionEndFunctor P).obj X' ◁
      (actionEndFunctor P).map f =
    (actionEndFunctor P).map (X' ◁ f) ≫ (actionEndTensorIso P X' Y).inv := by
  apply MonoidalOpposite.hom_ext
  exact
    congrArg Cat.Hom₂.toNatTrans
      (P.toOplax.mapComp_naturality_left f.mop (mop X')).symm

/-- Actual associativity inherited from pseudofunctor composition coherence. -/
private theorem actionEndTensor_inv_associativity (X Y Z : C) :
    (actionEndTensorIso P (X ⊗ Y) Z).inv ≫
      (actionEndTensorIso P X Y).inv ▷ (actionEndFunctor P).obj Z ≫
        (α_ ((actionEndFunctor P).obj X) ((actionEndFunctor P).obj Y)
          ((actionEndFunctor P).obj Z)).hom =
    (actionEndFunctor P).map (α_ X Y Z).hom ≫ (actionEndTensorIso P X (Y ⊗ Z)).inv ≫
      (actionEndFunctor P).obj X ◁ (actionEndTensorIso P Y Z).inv := by
  apply MonoidalOpposite.hom_ext
  ext d
  have h := congrArg (fun η => η.toNatTrans.app d)
    (P.mapComp_assoc_right_hom (a := s) (b := s) (c := s) (d := s) (mop Z) (mop Y) (mop X))
  dsimp [Bicategory.associator, instBicategoryMonoidalSingleObj] at h
  simp only [actionEndFunctor, mop_tensorObj, unmop_tensorObj,
    endofunctorMonoidalCategory_tensorObj_obj, actionEndTensorIso, Cat.Hom.comp_toFunctor,
    Functor.mapIso_symm, Iso.symm_inv, Functor.mapIso_hom, Cat.Hom.toNatIso_hom, mopFunctor_map,
    unmop_comp, Quiver.Hom.unmop_mop, unmop_whiskerRight, unmop_hom_associator, NatTrans.comp_app,
    endofunctorMonoidalCategory_whiskerLeft_app, endofunctorMonoidalCategory_associator_inv_app,
    Category.comp_id, mop_hom_associator, unmop_whiskerLeft,
    endofunctorMonoidalCategory_whiskerRight_app] at ⊢
  simp only [Cat.Hom.isoMk, Cat.coe_of, NatTrans.toCatHom₂_toNatTrans, Functor.associator_hom_app,
    Functor.comp_obj, Category.comp_id] at h
  convert h using 1

/-- Actual left unitality inherited from the pseudofunctor right unitor. -/
private theorem actionEndTensor_inv_left_unitality (X : C) :
    (λ_ ((actionEndFunctor P).obj X)).inv =
      (actionEndFunctor P).map (λ_ X).inv ≫ (actionEndTensorIso P (𝟙_ C) X).inv ≫
        (actionEndUnitIso P).inv ▷ (actionEndFunctor P).obj X := by
  apply MonoidalOpposite.hom_ext
  ext d
  have h := congrArg (fun η => η.toNatTrans.app d)
    (P.map₂_right_unitor (a := s) (b := s) (mop X))
  have i := congrArg (fun η => η.toNatTrans.app d)
    (P.map₂_comp (a := s) (b := s) (ρ_ (mop X)).inv (ρ_ (mop X)).hom)
  simp only [actionEndFunctor, unmop_tensorObj, unmop_tensorUnit,
    endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
    unmop_inv_leftUnitor, endofunctorMonoidalCategory_rightUnitor_inv_app, mop_tensorObj,
    mop_tensorUnit, mop_inv_leftUnitor, actionEndTensorIso, Cat.Hom.comp_toFunctor,
    Functor.mapIso_symm, Iso.symm_inv, Functor.mapIso_hom, Cat.Hom.toNatIso_hom, mopFunctor_map,
    actionEndUnitIso, Cat.Hom.id_toFunctor, unmop_comp, Quiver.Hom.unmop_mop, unmop_whiskerRight,
    NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app] at ⊢
  simp only [Cat.Hom.toNatTrans_comp, Cat.rightUnitor_hom_toNatTrans, Cat.whiskerLeft_toNatTrans,
    NatTrans.comp_app, Functor.rightUnitor_hom_app] at h
  dsimp [Bicategory.rightUnitor, instBicategoryMonoidalSingleObj] at h
  simp only [Category.comp_id] at h
  erw [← h]
  simpa only [Iso.inv_hom_id, P.map₂_id, Cat.Hom.toNatTrans_id,
    Cat.Hom.toNatTrans_comp, NatTrans.comp_app, NatTrans.id_app] using i

/-- Actual right unitality inherited from the pseudofunctor left unitor. -/
private theorem actionEndTensor_inv_right_unitality (X : C) :
    (ρ_ ((actionEndFunctor P).obj X)).inv =
      (actionEndFunctor P).map (ρ_ X).inv ≫ (actionEndTensorIso P X (𝟙_ C)).inv ≫
        (actionEndFunctor P).obj X ◁ (actionEndUnitIso P).inv := by
  apply MonoidalOpposite.hom_ext
  ext d
  have h := congrArg (fun η => η.toNatTrans.app d)
    (P.map₂_left_unitor (a := s) (b := s) (mop X))
  have i := congrArg (fun η => η.toNatTrans.app d)
    (P.map₂_comp (a := s) (b := s) (λ_ (mop X)).inv (λ_ (mop X)).hom)
  simp only [actionEndFunctor, unmop_tensorObj, unmop_tensorUnit,
    endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
    unmop_inv_rightUnitor, endofunctorMonoidalCategory_leftUnitor_inv_app, mop_tensorObj,
    mop_tensorUnit, mop_inv_rightUnitor, actionEndTensorIso, Cat.Hom.comp_toFunctor,
    Functor.mapIso_symm, Iso.symm_inv, Functor.mapIso_hom, Cat.Hom.toNatIso_hom, mopFunctor_map,
    actionEndUnitIso, Cat.Hom.id_toFunctor, unmop_comp, Quiver.Hom.unmop_mop, unmop_whiskerLeft,
    NatTrans.comp_app, endofunctorMonoidalCategory_whiskerRight_app] at ⊢
  simp only [Cat.Hom.toNatTrans_comp, Cat.leftUnitor_hom_toNatTrans, Cat.whiskerRight_toNatTrans,
    NatTrans.comp_app, Functor.leftUnitor_hom_app] at h
  dsimp [Bicategory.leftUnitor, instBicategoryMonoidalSingleObj] at h
  simp only [Category.comp_id] at h
  erw [← h]
  simpa only [Iso.inv_hom_id, P.map₂_id, Cat.Hom.toNatTrans_id,
    Cat.Hom.toNatTrans_comp, NatTrans.comp_app, NatTrans.id_app] using i

/-- Monoidal constraints inherited from the actual pseudofunctor coherence. -/
def actionEndCoreMonoidal : (actionEndFunctor P).CoreMonoidal :=
  Functor.CoreMonoidal.mk' (actionEndUnitIso P) (actionEndTensorIso P)
    (actionEndTensor_inv_natural_left P) (actionEndTensor_inv_natural_right P)
    (actionEndTensor_inv_associativity P) (actionEndTensor_inv_left_unitality P)
    (actionEndTensor_inv_right_unitality P)

/-- The genuine monoidal structure supplied by the native pseudofunctor. -/
instance actionEndFunctorMonoidal : (actionEndFunctor P).Monoidal :=
  (actionEndCoreMonoidal P).toMonoidal

/-- Recover the full monoidal left action, using the existing native action constructor. -/
@[expose, instance_reducible] def actionOfPseudofunctor : MonoidalLeftAction C (P.obj s) :=
  actionOfMonoidalFunctorToEndofunctorMop (actionEndFunctor P)

/-- The recovered action retains the original image of every acting object. -/
theorem actionOfPseudofunctor_obj (c : C) (d : P.obj s) :
    (actionOfPseudofunctor P).actionObj c d = (P.map (mop c)).toFunctor.obj d := by
  rfl

/-- The recovered action retains the original image of every acting morphism. -/
theorem actionOfPseudofunctor_homLeft {c c' : C} (f : c ⟶ c') (d : P.obj s) :
    (actionOfPseudofunctor P).actionHomLeft f d = (P.map₂ f.mop).toNatTrans.app d := by
  rfl

/-- The recovered action retains the original functor on every carrier morphism. -/
theorem actionOfPseudofunctor_homRight (c : C) {d d' : P.obj s} (f : d ⟶ d') :
    (actionOfPseudofunctor P).actionHomRight c f = (P.map (mop c)).toFunctor.map f := by
  rfl

/-- The recovered associator is the original comparison, with the left-action order. -/
theorem actionOfPseudofunctor_assoc_hom (c c' : C) (d : P.obj s) :
    ((actionOfPseudofunctor P).actionAssocIso c c' d).hom =
      (P.mapComp (mop c') (mop c)).hom.toNatTrans.app d := by
  rfl

/-- The recovered inverse associator is the original inverse comparison. -/
theorem actionOfPseudofunctor_assoc_inv (c c' : C) (d : P.obj s) :
    ((actionOfPseudofunctor P).actionAssocIso c c' d).inv =
      (P.mapComp (mop c') (mop c)).inv.toNatTrans.app d := by
  rfl

/-- The recovered unitor is the original unit comparison. -/
theorem actionOfPseudofunctor_unit_hom (d : P.obj s) :
    ((actionOfPseudofunctor P).actionUnitIso d).hom =
      (P.mapId s).hom.toNatTrans.app d := by
  rfl

/-- The recovered inverse unitor is the original inverse unit comparison. -/
theorem actionOfPseudofunctor_unit_inv (d : P.obj s) :
    ((actionOfPseudofunctor P).actionUnitIso d).inv =
      (P.mapId s).inv.toNatTrans.app d := by
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
