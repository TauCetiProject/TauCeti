/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-!
# Cofree modules over an internal monoid

Suppose tensoring on the left by the monoid object `A` admits a right adjoint.
The internal hom from `A` then carries a left action by precomposition with
right multiplication. This gives a right adjoint to the forgetful functor on
left modules. Evaluation at the unit is the counit.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj MonoidalClosed

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] [Closed A]

/-- The action on a cofree module, obtained by currying multiplication followed by evaluation. -/
def cofreeModAction (Y : C) : A ⊗ (A ⟶[C] Y) ⟶ (A ⟶[C] Y) :=
  curry (((freeMod A).obj (A ⟶[C] Y)).mod.smul ≫ (ihom.ev A).app Y)

/-- After uncurrying, the cofree action is multiplication on a free module. -/
theorem uncurry_cofreeModAction {X Y : C} (f : X ⟶ A ⟶[C] Y) :
    uncurry (A ◁ f ≫ cofreeModAction A Y) = ((freeMod A).obj X).mod.smul ≫ uncurry f := by
  rw [cofreeModAction, uncurry_natural_left, uncurry_curry, uncurry_eq]
  have h := ((freeMod A).map f).isModHom.smul_hom
  change _ ≫ A ◁ f = A ◁ A ◁ f ≫ _ at h
  rw [← Category.assoc, ← h, Category.assoc]

/-- Precomposition by right multiplication defines a left module structure. -/
@[instance_reducible]
def cofreeModObj (Y : C) : ModObj A (A ⟶[C] Y) where
  smul := cofreeModAction A Y
  one_smul := by
    change η[A] ▷ _ ≫ cofreeModAction A Y = (λ_ _).hom
    apply uncurry_injective
    rw [uncurry_natural_left, cofreeModAction, uncurry_curry, freeMod_smul, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
    rw [uncurry_eq]
    simp
  mul_smul := by
    change μ[A] ▷ _ ≫ cofreeModAction A Y =
      (α_ _ _ _).hom ≫ A ◁ cofreeModAction A Y ≫ cofreeModAction A Y
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_cofreeModAction,
      cofreeModAction, uncurry_curry]
    let := freeModObj A (A ⟶[C] Y)
    rw [freeMod_smul A (A ⊗ (A ⟶[C] Y)), Category.assoc,
      ModObj.mul_smul_self_assoc A (A ⊗ (A ⟶[C] Y)), Iso.inv_hom_id_assoc]
    rw [freeMod_smul, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]

/-- The cofree left module functor. Its underlying object at `Y` is the internal hom from `A`. -/
abbrev cofreeMod : C ⥤ Mod C A where
  obj Y := { X := A ⟶[C] Y, mod := cofreeModObj A Y }
  map {Y Z} f := Mod.Hom.mk' ((ihom A).map f) (by
    change cofreeModAction A Y ≫ (ihom A).map f = A ◁ (ihom A).map f ≫ cofreeModAction A Z
    apply uncurry_injective
    rw [uncurry_cofreeModAction, uncurry_natural_right, uncurry_ihom_map, cofreeModAction,
      uncurry_curry, Category.assoc])
  map_id Y := Mod.hom_ext _ _ ((ihom A).map_id Y)
  map_comp f g := Mod.hom_ext _ _ ((ihom A).map_comp f g)

/-- Forgetting the cofree action recovers the internal hom functor. -/
theorem cofreeMod_comp_forget : cofreeMod A ⋙ Mod.forget _ = ihom A := rfl

/-- Underlying maps between cofree modules are postcomposition in the internal hom. -/
@[simp]
lemma cofreeMod_map_hom {Y Z : C} (f : Y ⟶ Z) :
    ((cofreeMod A).map f).hom = (ihom A).map f := rfl

/-- Evaluation of a cofree module at the unit of the monoid. -/
def cofreeModπ (Y : C) : (A ⟶[C] Y) ⟶ Y :=
  freeModι A _ ≫ (ihom.ev A).app Y

/-- Evaluate after acting at the unit to recover evaluation at an arbitrary element. -/
theorem cofreeModAction_π (Y : C) :
    cofreeModAction A Y ≫ cofreeModπ A Y = (ihom.ev A).app Y := by
  rw [cofreeModπ, freeModι_naturality_assoc]
  change freeModι A _ ≫ A ◁ cofreeModAction A Y ≫ _ = _
  rw [cofreeModAction, whiskerLeft_curry_ihom_ev_app, freeMod_smul]
  rw [Category.assoc, freeModι_tensor_assoc, ← comp_whiskerRight_assoc, freeModι_def,
    Category.assoc, MonObj.one_mul, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Lift a map to a cofree module by precomposing with the action and currying. -/
def cofreeModLift (M : Mod C A) {Y : C} (f : M.X ⟶ Y) : M ⟶ (cofreeMod A).obj Y :=
  Mod.Hom.mk' (curry (M.mod.smul ≫ f)) (by
    change _ = A ◁ curry (M.mod.smul ≫ f) ≫ cofreeModAction A Y
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_cofreeModAction, uncurry_curry,
      freeMod_smul, Category.assoc, ModObj.mul_smul_self_assoc, Iso.inv_hom_id_assoc])

/-- The lift has the prescribed transpose. -/
@[simp]
lemma cofreeModLift_hom (M : Mod C A) {Y : C} (f : M.X ⟶ Y) :
    (cofreeModLift A M f).hom = curry (M.mod.smul ≫ f) := (rfl)

/-- Evaluation at the unit recovers the original map. -/
@[simp, reassoc]
lemma cofreeModLift_π (M : Mod C A) {Y : C} (f : M.X ⟶ Y) :
    (cofreeModLift A M f).hom ≫ cofreeModπ A Y = f := by
  rw [cofreeModπ, freeModι_naturality_assoc, cofreeModLift_hom]
  change freeModι A _ ≫ A ◁ curry (M.mod.smul ≫ f) ≫ _ = f
  rw [whiskerLeft_curry_ihom_ev_app, freeModι_def, Category.assoc,
    ModObj.one_smul_self_assoc, Iso.inv_hom_id_assoc]

/-- Every morphism to a cofree module is the lift of its evaluation at the unit. -/
@[simp]
lemma cofreeModLift_eval (M : Mod C A) {Y : C} (f : M ⟶ (cofreeMod A).obj Y) :
    cofreeModLift A M (f.hom ≫ cofreeModπ A Y) = f := by
  apply Mod.hom_ext
  rw [cofreeModLift_hom, curry_eq_iff, ← Category.assoc, f.isModHom.smul_hom, Category.assoc]
  change A ◁ f.hom ≫ cofreeModAction A Y ≫ _ = _
  rw [cofreeModAction_π, uncurry_eq]

/-- The universal property of a cofree left module. -/
def cofreeModHomEquiv (M : Mod C A) (Y : C) :
    (M.X ⟶ Y) ≃ (M ⟶ (cofreeMod A).obj Y) where
  toFun := cofreeModLift A M
  invFun f := f.hom ≫ cofreeModπ A Y
  left_inv f := cofreeModLift_π A M f
  right_inv f := cofreeModLift_eval A M f

/-- The cofree module construction is right adjoint to the forgetful functor. -/
def cofreeModAdjunction : Mod.forget (D := C) A ⊣ cofreeMod A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := cofreeModHomEquiv A
      homEquiv_naturality_left_symm := by
        intro M N Y f g
        change (f ≫ g).hom ≫ cofreeModπ A Y = f.hom ≫ g.hom ≫ cofreeModπ A Y
        rw [Mod.comp_hom', Category.assoc]
      homEquiv_naturality_right := by
        intro M Y Z f g
        change M.X ⟶ Y at f
        change cofreeModLift A M (f ≫ g) = cofreeModLift A M f ≫ (cofreeMod A).map g
        apply Mod.hom_ext
        rw [Mod.comp_hom', cofreeModLift_hom, cofreeModLift_hom, cofreeMod_map_hom,
          ← Category.assoc, curry_natural_right] }

/-- The adjunction uses the explicit cofree module lifts. -/
theorem cofreeModAdjunction_homEquiv (M : Mod C A) (Y : C) :
    (cofreeModAdjunction A).homEquiv M Y = cofreeModHomEquiv A M Y := by
  rw [cofreeModAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

end TauCeti
