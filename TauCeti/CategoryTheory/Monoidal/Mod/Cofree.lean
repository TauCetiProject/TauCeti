/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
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

open CategoryTheory MonoidalCategory MonObj MonoidalClosed MorphismProperty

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
  rw [← freeMod_map_smul_assoc]

/-- Precomposition by right multiplication defines a left module structure. -/
@[instance_reducible]
def cofreeModObj (Y : C) : ModObj A (A ⟶[C] Y) where
  smul := cofreeModAction A Y
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    apply uncurry_injective
    simp only [uncurry_natural_left, cofreeModAction, uncurry_curry, freeMod_smul,
      Category.assoc, associator_inv_naturality_middle_assoc]
    rw [← comp_whiskerRight_assoc, uncurry_eq]
    simp
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_cofreeModAction]
    simp only [cofreeModAction, uncurry_curry]
    -- Use the free action on the tensor product in the module associativity law.
    let := freeModObj A (A ⟶[C] Y)
    simp only [freeMod_smul A (A ⊗ (A ⟶[C] Y)), Category.assoc,
      ModObj.mul_smul_self_assoc A (A ⊗ (A ⟶[C] Y)), Iso.inv_hom_id_assoc]
    rw [freeMod_smul, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]

/-- The cofree left module functor. Its underlying object at `Y` is the internal hom from `A`. -/
abbrev cofreeMod : C ⥤ Mod C A where
  obj Y := { X := A ⟶[C] Y, mod := cofreeModObj A Y }
  map {Y Z} f := Mod.Hom.mk' ((ihom A).map f) (by
    dsimp only [ModObj.smul, cofreeModObj, selfLeftAction_actionHomRight]
    apply uncurry_injective
    rw [uncurry_cofreeModAction, uncurry_natural_right]
    simp [uncurry_ihom_map, cofreeModAction])
  map_id Y := Mod.hom_ext _ _ ((ihom A).map_id Y)
  map_comp f g := Mod.hom_ext _ _ ((ihom A).map_comp f g)

/-- The action of the cofree module is precomposition by right multiplication. -/
@[simp]
lemma cofreeMod_smul (Y : C) :
    ((cofreeMod A).obj Y).mod.smul = cofreeModAction A Y := (rfl)

/-- Forgetting the cofree action recovers the internal hom functor. -/
theorem cofreeMod_comp_forget : cofreeMod A ⋙ Mod.forget _ = ihom A := rfl

/-- Underlying maps between cofree modules are postcomposition in the internal hom. -/
@[simp]
lemma cofreeMod_map_hom {Y Z : C} (f : Y ⟶ Z) :
    ((cofreeMod A).map f).hom = (ihom A).map f := rfl

/-- Evaluation of a cofree module at the unit of the monoid. -/
def cofreeModπ (Y : C) : (A ⟶[C] Y) ⟶ Y :=
  freeModι A _ ≫ (ihom.ev A).app Y

/-- Evaluation at the unit, after applying a transpose, restricts to the free generators. -/
lemma comp_cofreeModπ {X Y : C} (f : X ⟶ A ⟶[C] Y) :
    f ≫ cofreeModπ A Y = freeModι A X ≫ uncurry f := by
  rw [cofreeModπ, freeModι_naturality_assoc, uncurry_eq]
  simp only [Mod.Hom.mk'_hom]

/-- Evaluation at the unit is natural in the target. -/
@[reassoc (attr := simp)]
lemma cofreeModπ_naturality {Y Z : C} (f : Y ⟶ Z) :
    (ihom A).map f ≫ cofreeModπ A Z = cofreeModπ A Y ≫ f := by
  rw [comp_cofreeModπ, uncurry_ihom_map, cofreeModπ, Category.assoc]

/-- Acting by an element and then evaluating at the unit is evaluation at that element. -/
@[reassoc (attr := simp)]
theorem cofreeModAction_π (Y : C) :
    cofreeModAction A Y ≫ cofreeModπ A Y = (ihom.ev A).app Y := by
  rw [comp_cofreeModπ, cofreeModAction, uncurry_curry]
  simp only [freeMod_smul, Category.assoc, freeModι_tensor_assoc]
  rw [← comp_whiskerRight_assoc, freeModι_def]
  simp

/-- Lift a map to a cofree module by precomposing with the action and currying. -/
def cofreeModLift (M : Mod C A) {Y : C} (f : M.X ⟶ Y) : M ⟶ (cofreeMod A).obj Y :=
  Mod.Hom.mk' (curry (M.mod.smul ≫ f)) (by
    rw [selfLeftAction_actionHomRight, cofreeMod_smul]
    apply uncurry_injective
    rw [uncurry_cofreeModAction]
    simp [uncurry_natural_left])

/-- The lift has the prescribed transpose. -/
@[simp]
lemma cofreeModLift_hom (M : Mod C A) {Y : C} (f : M.X ⟶ Y) :
    (cofreeModLift A M f).hom = curry (M.mod.smul ≫ f) := (rfl)

/-- Evaluation at the unit recovers the original map. -/
@[simp↓, reassoc (attr := simp↓)]
lemma cofreeModLift_π (M : Mod C A) {Y : C} (f : M.X ⟶ Y) :
    (cofreeModLift A M f).hom ≫ cofreeModπ A Y = f := by
  rw [comp_cofreeModπ, cofreeModLift_hom, uncurry_curry]
  simp [freeModι_def]

/-- Every morphism to a cofree module is the lift of its evaluation at the unit. -/
@[simp]
lemma cofreeModLift_eval (M : Mod C A) {Y : C} (f : M ⟶ (cofreeMod A).obj Y) :
    cofreeModLift A M (f.hom ≫ cofreeModπ A Y) = f := by
  apply Mod.hom_ext
  rw [cofreeModLift_hom, curry_eq_iff, ← Category.assoc, f.isModHom.smul_hom]
  simp [uncurry_eq]

/-- The universal property of a cofree left module. -/
def cofreeModHomEquiv (M : Mod C A) (Y : C) :
    (M.X ⟶ Y) ≃ (M ⟶ (cofreeMod A).obj Y) where
  toFun := cofreeModLift A M
  invFun f := f.hom ≫ cofreeModπ A Y
  left_inv f := cofreeModLift_π A M f
  right_inv f := cofreeModLift_eval A M f

/-- The forward hom-set bijection lifts the given map. -/
@[simp]
lemma cofreeModHomEquiv_apply (M : Mod C A) (Y : C) (f : M.X ⟶ Y) :
    dsimp% cofreeModHomEquiv A M Y f = cofreeModLift A M f := (rfl)

/-- The inverse hom-set bijection evaluates at the unit. -/
@[simp]
lemma cofreeModHomEquiv_symm_apply (M : Mod C A) (Y : C) (f : M ⟶ (cofreeMod A).obj Y) :
    dsimp% (cofreeModHomEquiv A M Y).symm f = f.hom ≫ cofreeModπ A Y := (rfl)

/-- Maps into a cofree module are determined by evaluation at the unit. -/
@[ext]
lemma cofreeMod_hom_ext {M : Mod C A} {Y : C} {f g : M ⟶ (cofreeMod A).obj Y}
    (h : f.hom ≫ cofreeModπ A Y = g.hom ≫ cofreeModπ A Y) : f = g :=
  (cofreeModHomEquiv A M Y).symm.injective h

/-- Precomposing a lift by a module map precomposes its evaluation by the underlying map. -/
@[reassoc (attr := simp)]
lemma comp_cofreeModLift {M N : Mod C A} {Y : C} (g : M ⟶ N) (f : N.X ⟶ Y) :
    g ≫ cofreeModLift A N f = cofreeModLift A M (g.hom ≫ f) := by
  apply cofreeMod_hom_ext
  rw [Mod.comp_hom', Category.assoc, cofreeModLift_π, cofreeModLift_π]

/-- Postcomposition of a cofree lift is induced by postcomposition on its underlying map. -/
@[reassoc (attr := simp)]
lemma cofreeModLift_comp (M : Mod C A) {Y Z : C} (f : M.X ⟶ Y) (g : Y ⟶ Z) :
    cofreeModLift A M f ≫ (cofreeMod A).map g = cofreeModLift A M (f ≫ g) := by
  apply cofreeMod_hom_ext
  simp only [Mod.comp_hom', Mod.Hom.mk'_hom, Category.assoc, cofreeModπ_naturality,
    cofreeModLift_π, cofreeModLift_π_assoc]

/-- The cofree module construction is right adjoint to the forgetful functor. -/
def cofreeModAdjunction : Mod.forget (D := C) A ⊣ cofreeMod A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := cofreeModHomEquiv A
      homEquiv_naturality_left_symm := by
        intro M N Y f g
        -- In the inverse bijection we compose the underlying map with evaluation.
        refine (cofreeModHomEquiv_symm_apply A M Y (f ≫ g)).trans ?_
        rw [Mod.comp_hom', Category.assoc]
        exact congrArg (f.hom ≫ ·) (cofreeModHomEquiv_symm_apply A N Y g).symm
      homEquiv_naturality_right := by
        intro M Y Z f g
        exact (cofreeModLift_comp A M f g).symm }

/-- The adjunction uses the explicit cofree module lifts. -/
@[simp]
theorem cofreeModAdjunction_homEquiv (M : Mod C A) (Y : C) :
    (cofreeModAdjunction A).homEquiv M Y = cofreeModHomEquiv A M Y := by
  rw [cofreeModAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The unit of the adjunction lifts the identity of the underlying object. -/
@[simp]
lemma cofreeModAdjunction_unit_app (M : Mod C A) :
    dsimp% (cofreeModAdjunction A).unit.app M = cofreeModLift A M (𝟙 M.X) := by
  rw [← Adjunction.homEquiv_id, cofreeModAdjunction_homEquiv]
  exact cofreeModHomEquiv_apply A M M.X (𝟙 M.X)

/-- The counit of the adjunction evaluates at the monoid unit. -/
@[simp]
lemma cofreeModAdjunction_counit_app (Y : C) :
    dsimp% (cofreeModAdjunction A).counit.app Y = cofreeModπ A Y := by
  rw [← Adjunction.homEquiv_symm_id, cofreeModAdjunction_homEquiv]
  -- Evaluating the underlying identity of the cofree module gives its projection.
  refine (cofreeModHomEquiv_symm_apply A ((cofreeMod A).obj Y) Y (𝟙 _)).trans ?_
  rw [Mod.id_hom', Category.id_comp]

/-- Forgetting modules preserves left lifting against maps whose cofree maps lie over `T`. -/
theorem llp_inverseImage_ihom_hom_of_llp {Q X : Mod C A} (q : Q ⟶ X) (T : MorphismProperty C)
    (hq : (T.inverseImage (Mod.forget A)).llp q) : (T.inverseImage (ihom A)).llp q.hom :=
  -- The identity witness uses the definitional equality cofreeMod A ⋙ Mod.forget A = ihom A.
  (cofreeModAdjunction A).strictMap_llp_le_llp (P := T.inverseImage (Mod.forget A))
    (W := T.inverseImage (ihom A)) (fun _ _ _ hf ↦ hf) _ ⟨hq⟩

end TauCeti
