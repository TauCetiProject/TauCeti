/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Coherence
import all TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Linear.FunctorCategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The two-sided action of the linear tensor category

The tensor category of pairs acts on `C` by `X ⊗ (Z ⊗ unmop Y)`.
The tensor comparison reverses the order in the second factor, and the action
extends from pure tensor morphisms to all morphisms by linearity.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 2.1.5, Example 7.4.2, and Example 7.9.14.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits MonoidalPreadditive
open scoped MonoidalLeftAction

namespace TauCeti.DeligneProduct

universe w v u

variable (k : Type w) [CommSemiring k] (C : Type u) [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Scalar-linear extension of the two-sided bifunctor to tensor morphisms of pairs. -/
@[expose, implicit_reducible] def twoSidedLinearTensorFunctor :
    LinearTensor k C Cᴹᵒᵖ ⥤ C ⥤ C :=
  (LinearTensor.lift k (twoSidedTensorBifunctor C)).copyObj
    (fun P ↦ tensorRight (unmop P.snd) ⋙ tensorLeft P.fst)
    (fun P ↦ eqToIso ((LinearTensor.lift_obj (k := k) (twoSidedTensorBifunctor C) P).trans
      (twoSidedTensorBifunctor_obj_obj C P.fst P.snd)))

/-- The two-sided summand acts by tensoring on the left and right. -/
@[simp]
theorem twoSidedLinearTensorFunctor_obj_obj (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedLinearTensorFunctor k C).obj P).obj Z = P.fst ⊗ (Z ⊗ unmop P.snd) := rfl

@[simp]
theorem twoSidedLinearTensorFunctor_map_tmul_app
    {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y') (Z : C) :
    ((twoSidedLinearTensorFunctor k C).map (LinearTensor.tmul f g)).app Z =
      f ⊗ₘ (Z ◁ g.unmop) := by
  dsimp only [twoSidedLinearTensorFunctor, Functor.copyObj, eqToIso.hom, eqToIso.inv]
  erw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  erw [LinearTensor.lift_map_tmul, NatTrans.comp_app]
  erw [twoSidedTensorBifunctor_map_app_app, twoSidedTensorBifunctor_obj_map_app]
  -- The copied objects use tensorRight ⋙ tensorLeft, so all comparison transports
  -- reduce to identities before the two whiskerings are matched with tensorHom_def.
  repeat' first | erw [eqToHom_refl] | erw [Category.id_comp] | erw [Category.comp_id]
  simp only [tensorHom_def]
  exact (Eq.refl _).symm

@[simp]
theorem twoSidedLinearTensorFunctor_obj_map (P : LinearTensor k C Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    ((twoSidedLinearTensorFunctor k C).obj P).map h =
      P.fst ◁ (h ▷ unmop P.snd) := by
  exact (Eq.refl _).symm

/-- The single object-copy comparison for the linear tensor extension. -/
noncomputable def twoSidedLinearTensorFunctorIso :
    LinearTensor.lift k (twoSidedTensorBifunctor C) ≅ twoSidedLinearTensorFunctor k C :=
  (LinearTensor.lift k (twoSidedTensorBifunctor C)).isoCopyObj
    (fun P ↦ tensorRight (unmop P.snd) ⋙ tensorLeft P.fst)
    (fun P ↦ eqToIso ((LinearTensor.lift_obj (k := k) (twoSidedTensorBifunctor C) P).trans
      (twoSidedTensorBifunctor_obj_obj C P.fst P.snd)))

/-- The forward object-copy comparison is the prescribed object transport. -/
@[simp]
theorem twoSidedLinearTensorFunctorIso_hom_app (P : LinearTensor k C Cᴹᵒᵖ) :
    (twoSidedLinearTensorFunctorIso k C).hom.app P =
      eqToHom ((LinearTensor.lift_obj (k := k) (twoSidedTensorBifunctor C) P).trans
        (twoSidedTensorBifunctor_obj_obj C P.fst P.snd)) := by
  rfl

/-- The inverse object-copy comparison is the reverse prescribed object transport. -/
@[simp]
theorem twoSidedLinearTensorFunctorIso_inv_app (P : LinearTensor k C Cᴹᵒᵖ) :
    (twoSidedLinearTensorFunctorIso k C).inv.app P =
      eqToHom ((LinearTensor.lift_obj (k := k) (twoSidedTensorBifunctor C) P).trans
        (twoSidedTensorBifunctor_obj_obj C P.fst P.snd)).symm := by
  rfl

instance : (twoSidedLinearTensorFunctor k C).Additive :=
  Functor.additive_of_iso (twoSidedLinearTensorFunctorIso k C)

instance : (twoSidedLinearTensorFunctor k C).Linear k :=
  Functor.linear_of_iso k (twoSidedLinearTensorFunctorIso k C)

instance (P : LinearTensor k C Cᴹᵒᵖ) :
    ((twoSidedLinearTensorFunctor k C).obj P).Additive := by
  dsimp only [twoSidedLinearTensorFunctor, Functor.copyObj]
  infer_instance

/-- Each two-sided tensor summand is scalar-linear in the acted-on object. -/
instance (P : LinearTensor k C Cᴹᵒᵖ) :
    ((twoSidedLinearTensorFunctor k C).obj P).Linear k := by
  dsimp only [twoSidedLinearTensorFunctor, Functor.copyObj]
  infer_instance

/-- The total action of pure tensor morphisms is the corresponding threefold tensor. -/
theorem twoSidedLinearTensorFunctor_actionHom_tmul
    {P Q : LinearTensor k C Cᴹᵒᵖ} {Z Z' : C}
    (f : P.fst ⟶ Q.fst) (g : P.snd ⟶ Q.snd) (h : Z ⟶ Z') :
    ((twoSidedLinearTensorFunctor k C).map (LinearTensor.tmul f g : P ⟶ Q)).app Z ≫
        ((twoSidedLinearTensorFunctor k C).obj Q).map h =
      f ⊗ₘ (h ⊗ₘ g.unmop) := by
  rw [twoSidedLinearTensorFunctor_map_tmul_app, twoSidedLinearTensorFunctor_obj_map]
  -- Reduce the copied object carriers so composition is checked at tensor objects.
  dsimp only [twoSidedLinearTensorFunctor, Functor.copyObj, Functor.comp_obj]
  simp only [tensorHom_def]
  rw [Category.assoc, ← whiskerLeft_comp, whisker_exchange]

section CoherenceProofs

/-- The two-sided action data before imposing its coherence identities. -/
@[expose, instance_reducible, local instance]
noncomputable def twoSidedLinearTensorActionStruct :
    MonoidalLeftActionStruct (LinearTensor k C Cᴹᵒᵖ) C where
  actionObj P Z := ((twoSidedLinearTensorFunctor k C).obj P).obj Z
  actionHomLeft f Z := ((twoSidedLinearTensorFunctor k C).map f).app Z
  actionHomRight P _ _ h := ((twoSidedLinearTensorFunctor k C).obj P).map h
  actionAssocIso P Q Z :=
    (twoSidedTensorPairAssocIso C P.fst Q.fst (unmop P.snd) (unmop Q.snd)).app Z
  actionUnitIso Z := (twoSidedTensorPairUnitIso C).app Z

-- Normalize the projections of the local action data in one place for its coherence proofs.
local macro "two_sided_action" : tactic =>
  `(tactic| dsimp only [MonoidalLeftAction.actionObj,
    MonoidalLeftAction.actionHom, MonoidalLeftAction.actionHomLeft,
    MonoidalLeftAction.actionHomRight, MonoidalLeftAction.actionAssocIso,
    MonoidalLeftAction.actionUnitIso, twoSidedLinearTensorActionStruct] at *)

/-- Naturality of the tensor comparison on arbitrary tensor morphisms. -/
private theorem twoSided_actionAssocIso_hom_naturality
    {P P' Q Q' : LinearTensor k C Cᴹᵒᵖ} {Z Z' : C}
    (f : P ⟶ P') (g : Q ⟶ Q') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊙ₗₘ h) ≫ (αₗ P' Q' Z').hom =
      (αₗ P Q Z).hom ≫ (f ⊙ₗₘ g ⊙ₗₘ h) := by
  two_sided_action
  induction f using LinearTensor.hom_induction_on with
  | add f f' hf hf' => simp_all only [add_tensor, Functor.map_add, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add]
  | tmul f₁ g₁ =>
    induction g using LinearTensor.hom_induction_on with
    | add g g' hg hg' => simp_all only [
        tensor_add, Functor.map_add, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add]
    | tmul f₂ g₂ =>
      simp only [LinearTensor.tensorObj_def, LinearTensor.tmul_tensorHom_tmul,
        twoSidedLinearTensorFunctor_actionHom_tmul]
      rw [twoSidedLinearTensorFunctor_actionHom_tmul k C
        (P := ⟨P.fst ⊗ Q.fst, P.snd ⊗ Q.snd⟩)
        (Q := ⟨P'.fst ⊗ Q'.fst, P'.snd ⊗ Q'.snd⟩) (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) h]
      -- Rewrite only the inner object through its public formula, preserving the
      -- dependent endpoints of the surrounding composite.
      dsimp only [twoSidedLinearTensorFunctor_obj_obj]
      erw [twoSidedLinearTensorFunctor_actionHom_tmul k C f₁ g₁
        (f₂ ⊗ₘ (h ⊗ₘ g₂.unmop))]
      have hx := twoSidedTensorPairAssocIso_hom_naturality C f₁ f₂ g₁.unmop g₂.unmop h
      simp only [twoSidedTensorPairAssocIso_hom_app] at hx
      simpa only [unmop_tensorHom, Iso.app_hom, twoSidedTensorPairAssocIso_hom_app] using hx

/-- Compatibility with tensoring a morphism on the left. -/
private theorem twoSided_whiskerLeft_actionHomLeft
    (P : LinearTensor k C Cᴹᵒᵖ) {Q Q' : LinearTensor k C Cᴹᵒᵖ}
    (f : Q ⟶ Q') (Z : C) :
    (P ◁ f) ⊵ₗ Z = (αₗ P Q Z).hom ≫ P ⊴ₗ (f ⊵ₗ Z) ≫ (αₗ P Q' Z).inv := by
  have h := twoSided_actionAssocIso_hom_naturality k C (𝟙 P) f (𝟙 Z)
  have h' := congrArg (fun t ↦ t ≫ (αₗ P Q' Z).inv) h
  two_sided_action
  erw [((twoSidedLinearTensorFunctor k C).obj (P ⊗ Q')).map_id Z,
    ((twoSidedLinearTensorFunctor k C).obj Q').map_id Z,
    (twoSidedLinearTensorFunctor k C).map_id P, NatTrans.id_app] at h'
  simp only [tensorHom_def, id_whiskerRight, Category.id_comp, Category.assoc] at h'
  repeat' erw [Category.comp_id] at h'
  erw [Iso.hom_inv_id, Category.comp_id] at h'
  exact h'

/-- Compatibility with tensoring a morphism on the right. -/
private theorem twoSided_whiskerRight_actionHomLeft
    {P P' : LinearTensor k C Cᴹᵒᵖ} (Q : LinearTensor k C Cᴹᵒᵖ)
    (f : P ⟶ P') (Z : C) :
    (f ▷ Q) ⊵ₗ Z = (αₗ P Q Z).hom ≫ f ⊵ₗ (Q ⊙ₗ Z : C) ≫ (αₗ P' Q Z).inv := by
  have h := twoSided_actionAssocIso_hom_naturality k C f (𝟙 Q) (𝟙 Z)
  have h' := congrArg (fun t ↦ t ≫ (αₗ P' Q Z).inv) h
  two_sided_action
  erw [((twoSidedLinearTensorFunctor k C).obj (P' ⊗ Q)).map_id Z,
    ((twoSidedLinearTensorFunctor k C).obj Q).map_id Z,
    (twoSidedLinearTensorFunctor k C).map_id Q, NatTrans.id_app] at h'
  simp only [tensorHom_def, whiskerLeft_id, Category.comp_id, Category.assoc] at h'
  erw [Iso.hom_inv_id, Category.comp_id] at h'
  erw [((twoSidedLinearTensorFunctor k C).obj P').map_id
    (((twoSidedLinearTensorFunctor k C).obj Q).obj Z), Category.id_comp] at h'
  exact h'

/-- The pentagon identity for two-sided tensoring. -/
private theorem twoSided_associator_actionHom
    (P Q R : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (α_ P Q R).hom ⊵ₗ Z ≫ (αₗ P (Q ⊗ R) Z).hom ≫ P ⊴ₗ (αₗ Q R Z).hom =
      (αₗ (P ⊗ Q) R Z).hom ≫ (αₗ P Q (R ⊙ₗ Z)).hom := by
  two_sided_action
  dsimp only [Iso.app]
  simp only [LinearTensor.associator_def, LinearTensor.isoMk,
    twoSidedLinearTensorFunctor_map_tmul_app, twoSidedTensorPairAssocIso_hom_app]
  erw [twoSidedLinearTensorFunctor_obj_map]
  simp only [unmop_hom_associator]
  dsimp
  monoidal

/-- The left unit identity for two-sided tensoring. -/
private theorem twoSided_leftUnitor_actionHom
    (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (λ_ P).hom ⊵ₗ Z = (αₗ (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) P Z).hom ≫ (λₗ _).hom := by
  two_sided_action
  dsimp only [Iso.app]
  simp only [LinearTensor.leftUnitor_def, LinearTensor.isoMk,
    twoSidedLinearTensorFunctor_map_tmul_app,
    twoSidedTensorPairAssocIso_hom_app, twoSidedTensorPairUnitIso_hom_app]
  dsimp
  monoidal

/-- The right unit identity for two-sided tensoring. -/
private theorem twoSided_rightUnitor_actionHom
    (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (ρ_ P).hom ⊵ₗ Z = (αₗ P (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) Z).hom ≫ P ⊴ₗ (λₗ Z).hom := by
  two_sided_action
  dsimp only [Iso.app]
  simp only [LinearTensor.rightUnitor_def, LinearTensor.isoMk,
    twoSidedLinearTensorFunctor_map_tmul_app,
    twoSidedTensorPairAssocIso_hom_app, twoSidedTensorPairUnitIso_hom_app]
  erw [twoSidedLinearTensorFunctor_obj_map]
  dsimp
  monoidal

end CoherenceProofs

/-- The coherent left action of the linear tensor category by two-sided tensoring. -/
@[expose, instance_reducible] noncomputable def twoSidedLinearTensorAction :
    MonoidalLeftAction (LinearTensor k C Cᴹᵒᵖ) C where
  toMonoidalLeftActionStruct := twoSidedLinearTensorActionStruct k C
  actionHomRight_id := by
    intro P Z
    exact ((twoSidedLinearTensorFunctor k C).obj P).map_id Z
  id_actionHomLeft := by
    intro P Z
    exact congrArg (fun t ↦ t.app Z) ((twoSidedLinearTensorFunctor k C).map_id P)
  actionHom_comp := by
    intro P Q R Z Z' Z'' f₁ f₂ g₁ g₂
    exact (Functor.uncurry.obj (twoSidedLinearTensorFunctor k C)).map_comp
      (Prod.mkHom f₁ g₁) (Prod.mkHom f₂ g₂)
  actionAssocIso_hom_naturality := by exact twoSided_actionAssocIso_hom_naturality k C
  actionUnitIso_hom_naturality := by
    intro Z Z' h
    exact ((twoSidedTensorPairUnitIso C).hom.naturality h).symm
  whiskerLeft_actionHomLeft := by exact twoSided_whiskerLeft_actionHomLeft k C
  whiskerRight_actionHomLeft := by exact twoSided_whiskerRight_actionHomLeft k C
  associator_actionHom := by exact twoSided_associator_actionHom k C
  leftUnitor_actionHom := by exact twoSided_leftUnitor_actionHom k C
  rightUnitor_actionHom := by exact twoSided_rightUnitor_actionHom k C

section ActionAPI

/-- The canonical two-sided action used by the scalar-linearity instances below. -/
noncomputable local instance : MonoidalLeftAction (LinearTensor k C Cᴹᵒᵖ) C :=
  twoSidedLinearTensorAction k C

/-- The object formula of the coherent two-sided action. -/
@[simp]
theorem twoSidedLinearTensorAction_actionObj (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    P ⊙ₗ Z = P.fst ⊗ (Z ⊗ unmop P.snd) := (rfl)

/-- Two-sided tensoring on a morphism of the acted-on category. -/
@[simp]
theorem twoSidedLinearTensorAction_actionHomRight (P : LinearTensor k C Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    P ⊴ₗ h = P.fst ◁ (h ▷ unmop P.snd) := by
  exact (Eq.refl _).symm

/-- A pure morphism acts by tensoring on its two sides. -/
@[simp]
theorem twoSidedLinearTensorAction_actionHomLeft_tmul
    {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y') (Z : C) :
    (LinearTensor.tmul (k := k) f g) ⊵ₗ Z = f ⊗ₘ (Z ◁ g.unmop) :=
  twoSidedLinearTensorFunctor_map_tmul_app k C f g Z

/-- Simultaneous pure tensor and acted-on morphisms give the threefold tensor. -/
@[simp]
theorem twoSidedLinearTensorAction_actionHom_tmul
    {P Q : LinearTensor k C Cᴹᵒᵖ} {Z Z' : C}
    (f : P.fst ⟶ Q.fst) (g : P.snd ⟶ Q.snd) (h : Z ⟶ Z') :
    (LinearTensor.tmul f g : P ⟶ Q) ⊙ₗₘ h = f ⊗ₘ (h ⊗ₘ g.unmop) :=
  twoSidedLinearTensorFunctor_actionHom_tmul k C f g h

/-- The associativity component of the coherent two-sided action. -/
@[simp]
theorem twoSidedLinearTensorAction_actionAssocIso_hom
    (P Q : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (αₗ P Q Z).hom =
      (twoSidedTensorPairAssocIso C P.fst Q.fst (unmop P.snd) (unmop Q.snd)).hom.app Z := (rfl)

/-- The inverse associativity component of the coherent two-sided action. -/
@[simp]
theorem twoSidedLinearTensorAction_actionAssocIso_inv
    (P Q : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (αₗ P Q Z).inv =
      (twoSidedTensorPairAssocIso C P.fst Q.fst (unmop P.snd) (unmop Q.snd)).inv.app Z := (rfl)

/-- The unit component of the coherent two-sided action. -/
@[simp]
theorem twoSidedLinearTensorAction_actionUnitIso_hom (Z : C) :
    (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom = (twoSidedTensorPairUnitIso C).hom.app Z := (rfl)

/-- The inverse unit component of the coherent two-sided action. -/
@[simp]
theorem twoSidedLinearTensorAction_actionUnitIso_inv (Z : C) :
    (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).inv = (twoSidedTensorPairUnitIso C).inv.app Z := (rfl)

instance (P : LinearTensor k C Cᴹᵒᵖ) : (MonoidalLeftAction.actionLeft C P).Additive :=
  inferInstanceAs ((twoSidedLinearTensorFunctor k C).obj P).Additive

instance (P : LinearTensor k C Cᴹᵒᵖ) : (MonoidalLeftAction.actionLeft C P).Linear k :=
  inferInstanceAs (((twoSidedLinearTensorFunctor k C).obj P).Linear k)

instance (Z : C) : (MonoidalLeftAction.actionRight (LinearTensor k C Cᴹᵒᵖ) Z).Additive :=
  by
    -- The right-action functor is evaluation of the additive two-sided functor at Z.
    change (twoSidedLinearTensorFunctor k C ⋙ (evaluation C C).obj Z).Additive
    infer_instance

instance (Z : C) : (MonoidalLeftAction.actionRight (LinearTensor k C Cᴹᵒᵖ) Z).Linear k :=
  by
    -- The right-action functor is evaluation of the scalar-linear two-sided functor at Z.
    change (twoSidedLinearTensorFunctor k C ⋙ (evaluation C C).obj Z).Linear k
    infer_instance

end ActionAPI

end TauCeti.DeligneProduct
