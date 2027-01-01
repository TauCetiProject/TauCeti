/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-! # Right modules over the image of the tensor unit

A lax monoidal functor `F : C ⥤ D` makes each `F.obj X` a right module over
`F.obj (𝟙_ C)`. The action is the lax tensor comparison followed by the image of
the right unitor. Right modules are encoded as left `Mod` objects in `Dᴹᵒᵖ`.
The resulting functor forgets naturally to `F` after applying `unmopFunctor`.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.LaxMonoidal]

/-- The image of `X` is acted on by the image of the tensor unit on its right. -/
def rightUnitAction (X : C) : F.obj X ⊗ F.obj (𝟙_ C) ⟶ F.obj X :=
  LaxMonoidal.μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom

/-- The right action is the lax tensor comparison followed by the mapped right unitor. -/
theorem rightUnitAction_def (X : C) :
    F.rightUnitAction X = LaxMonoidal.μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom :=
  (rfl)

/-- The lax unit acts as the right unitor. -/
@[reassoc (attr := simp)]
theorem rightUnitAction_unit (X : C) :
    F.obj X ◁ LaxMonoidal.ε F ≫ F.rightUnitAction X = (ρ_ (F.obj X)).hom := by
  simpa only [rightUnitAction, Category.assoc] using (LaxMonoidal.right_unitality F X).symm

/-- Acting with the multiplication on the image of the unit agrees with two successive actions. -/
@[reassoc (attr := simp)]
theorem rightUnitAction_assoc (X : C) :
    F.obj X ◁ LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫
        F.obj X ◁ F.map (λ_ (𝟙_ C)).hom ≫ F.rightUnitAction X =
      (α_ (F.obj X) (F.obj (𝟙_ C)) (F.obj (𝟙_ C))).inv ≫
        F.rightUnitAction X ▷ F.obj (𝟙_ C) ≫ F.rightUnitAction X := by
  apply (cancel_epi (α_ (F.obj X) (F.obj (𝟙_ C)) (F.obj (𝟙_ C))).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  simp only [rightUnitAction, comp_whiskerRight,
    Category.assoc, LaxMonoidal.μ_natural_left_assoc, LaxMonoidal.μ_natural_right_assoc,
    ← LaxMonoidal.associativity_assoc, ← Functor.map_comp, MonoidalCategory.triangle_assoc]

/-- Every mapped morphism intertwines the right unit actions. -/
@[reassoc (attr := simp)]
theorem rightUnitAction_naturality {X Y : C} (f : X ⟶ Y) :
    F.rightUnitAction X ≫ F.map f =
      F.map f ▷ F.obj (𝟙_ C) ≫ F.rightUnitAction Y := by
  simp only [rightUnitAction, Category.assoc, LaxMonoidal.μ_natural_left_assoc,
    ← Functor.map_comp, rightUnitor_naturality]

/-- A lax monoidal functor lifts to right modules over its image of the tensor unit.
The target uses left modules in the monoidal opposite; its action is `rightUnitAction`. -/
def toRightModOfUnit :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    C ⥤ Mod Dᴹᵒᵖ (MonoidalOpposite.mop (F.obj (𝟙_ C))) := by
  letI := Functor.monObjObj (F := F) (𝟙_ C)
  refine
    { obj := fun X ↦
        { X := MonoidalOpposite.mop (F.obj X)
          mod :=
            { smul := (F.rightUnitAction X).mop
              one_smul := ?_
              mul_smul := ?_ } }
      map := fun f ↦ Mod.Hom.mk' (F.map f).mop ?_
      map_id := fun X ↦ ?_
      map_comp := fun f g ↦ ?_ }
  · apply Quiver.Hom.unmop_inj
    -- Unmopping the left action gives a right action; monObjObj transports the unit monoid.
    change F.obj X ◁ (LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ C))) ≫
      F.rightUnitAction X = (ρ_ (F.obj X)).hom
    simpa only [Functor.map_id, Category.comp_id] using F.rightUnitAction_unit X
  · apply Quiver.Hom.unmop_inj
    -- The opposite associator reverses order; monObjObj multiplication is μ followed by map λ.
    change F.obj X ◁ (LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom) ≫
        F.rightUnitAction X =
      (α_ (F.obj X) (F.obj (𝟙_ C)) (F.obj (𝟙_ C))).inv ≫
        F.rightUnitAction X ▷ F.obj (𝟙_ C) ≫ F.rightUnitAction X
    simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using
      F.rightUnitAction_assoc X
  · apply Quiver.Hom.unmop_inj
    -- A Mod morphism in the opposite intertwines the original right actions after unmopping.
    change F.rightUnitAction _ ≫ F.map f =
      F.map f ▷ F.obj (𝟙_ C) ≫ F.rightUnitAction _
    exact F.rightUnitAction_naturality f
  · apply Mod.Hom.ext
    apply Quiver.Hom.unmop_inj
    exact F.map_id X
  · apply Mod.Hom.ext
    apply Quiver.Hom.unmop_inj
    exact F.map_comp f g

/-- The carrier of the right-module lift is the image object in the monoidal opposite. -/
@[simp]
theorem toRightModOfUnit_obj_X (X : C) :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    (F.toRightModOfUnit.obj X).X = MonoidalOpposite.mop (F.obj X) := by
  -- Wrapping rfl keeps this simp lemma out of dsimp's rfl-lemma set, so dsimp
  -- does not unfold the opaque lift's carrier through this public identification.
  exact Eq.symm (by rfl)

/-- In the public carrier identifications, the lifted map is the original mapped morphism. -/
@[simp]
theorem toRightModOfUnit_map_hom {X Y : C} (f : X ⟶ Y) :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    eqToHom (F.toRightModOfUnit_obj_X X).symm ≫
      (F.toRightModOfUnit.map f).hom ≫ eqToHom (F.toRightModOfUnit_obj_X Y) =
        (F.map f).mop := by
  -- The carrier equality is definitionally reflexive, so both transports are identities.
  change 𝟙 (MonoidalOpposite.mop (F.obj X)) ≫ (F.map f).mop ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The lifted morphism intertwines the public carrier identifications. -/
@[reassoc]
theorem toRightModOfUnit_map_hom_comp {X Y : C} (f : X ⟶ Y) :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    (F.toRightModOfUnit.map f).hom ≫ eqToHom (F.toRightModOfUnit_obj_X Y) =
      eqToHom (F.toRightModOfUnit_obj_X X) ≫ (F.map f).mop := by
  let := Functor.monObjObj (F := F) (𝟙_ C)
  apply (cancel_epi (eqToHom (F.toRightModOfUnit_obj_X X).symm)).mp
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] using F.toRightModOfUnit_map_hom f

/-- In the public carrier identification, the lifted action is the original right unit action. -/
@[simp]
theorem toRightModOfUnit_obj_mod_smul (X : C) :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    eqToHom (congrArg (fun T ↦ MonoidalOpposite.mop (F.obj (𝟙_ C)) ⊗ T)
        (F.toRightModOfUnit_obj_X X).symm) ≫
      (F.toRightModOfUnit.obj X).mod.smul ≫ eqToHom (F.toRightModOfUnit_obj_X X) =
        (F.rightUnitAction X).mop := by
  -- The carrier equality is definitionally reflexive, so its whiskered transport is identity.
  change 𝟙 (MonoidalOpposite.mop (F.obj (𝟙_ C)) ⊗
      MonoidalOpposite.mop (F.obj X)) ≫ (F.rightUnitAction X).mop ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Forgetting the lifted right action and its opposite encoding recovers the original functor. -/
def toRightModOfUnitForgetIso :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    F.toRightModOfUnit ⋙ Mod.forget _ ⋙ unmopFunctor D ≅ F := by
  letI := Functor.monObjObj (F := F) (𝟙_ C)
  refine NatIso.ofComponents (fun X ↦ (eqToIso (F.toRightModOfUnit_obj_X X)).unmop) ?_
  intro X Y f
  -- Applying unmop to the public intertwining formula gives the required naturality.
  change (F.toRightModOfUnit.map f).hom.unmop ≫
      (eqToIso (F.toRightModOfUnit_obj_X Y)).hom.unmop =
        (eqToIso (F.toRightModOfUnit_obj_X X)).hom.unmop ≫ F.map f
  simpa only [eqToIso.hom, unmop_comp, Quiver.Hom.unmop_mop] using
    congrArg Quiver.Hom.unmop (F.toRightModOfUnit_map_hom_comp f)

/-- The forgetful isomorphism uses the public carrier identification at each object. -/
@[simp]
theorem toRightModOfUnitForgetIso_hom_app (X : C) :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    F.toRightModOfUnitForgetIso.hom.app X =
      (eqToHom (F.toRightModOfUnit_obj_X X)).unmop := by
  rfl

/-- The inverse forgetful isomorphism uses the inverse public carrier identification. -/
@[simp]
theorem toRightModOfUnitForgetIso_inv_app (X : C) :
    letI := Functor.monObjObj (F := F) (𝟙_ C)
    F.toRightModOfUnitForgetIso.inv.app X =
      (eqToHom (F.toRightModOfUnit_obj_X X).symm).unmop := by
  rfl

end CategoryTheory.Functor
