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
-- Object comparisons transport the lifted morphisms to explicit endofunctor carriers.
@[expose, implicit_reducible] def twoSidedLinearTensorFunctor :
    LinearTensor k C Cᴹᵒᵖ ⥤ C ⥤ C where
  obj P :=
    { obj Z := P.fst ⊗ (Z ⊗ unmop P.snd)
      map h := P.fst ◁ (h ▷ unmop P.snd)
      map_id Z := by simp
      map_comp f g := by simp }
  map {P Q} f :=
    eqToHom (twoSidedTensorBifunctor_obj_obj C P.fst P.snd).symm ≫
      (LinearTensor.lift k (twoSidedTensorBifunctor C)).map f ≫
        eqToHom (twoSidedTensorBifunctor_obj_obj C Q.fst Q.snd)
  map_id P := by simp
  map_comp f g := by
    erw [Functor.map_comp]
    ext Z
    -- Evaluate transports through the semireducible endofunctor carriers.
    repeat' first | erw [NatTrans.comp_app] | erw [eqToHom_app]
    simp only [Category.assoc]
    -- Cancel inverse transports through their semireducible object carriers.
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    repeat' first | erw [eqToHom_refl] | erw [Category.id_comp] | erw [Category.comp_id]

/-- The two-sided summand acts by tensoring on the left and right. -/
@[simp]
theorem twoSidedLinearTensorFunctor_obj_obj (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedLinearTensorFunctor k C).obj P).obj Z = P.fst ⊗ (Z ⊗ unmop P.snd) := rfl

@[simp]
theorem twoSidedLinearTensorFunctor_map_tmul_app
    {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y') (Z : C) :
    ((twoSidedLinearTensorFunctor k C).map (LinearTensor.tmul f g)).app Z =
      f ⊗ₘ (Z ◁ g.unmop) := by
  dsimp only [twoSidedLinearTensorFunctor]
  -- Evaluate the transported lifted map before using the pure tensor formula.
  repeat' first | erw [NatTrans.comp_app] | erw [eqToHom_app]
  simp only [tensorHom_def, LinearTensor.lift_obj, twoSidedTensorBifunctor_map_app_app,
    whiskerRight_tensor, Category.assoc, twoSidedTensorBifunctor_obj_map_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- These transports come from the defining object comparison.
  repeat' first | erw [eqToHom_refl] | erw [Category.id_comp] | erw [Category.comp_id]

@[simp]
theorem twoSidedLinearTensorFunctor_obj_map (P : LinearTensor k C Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    ((twoSidedLinearTensorFunctor k C).obj P).map h =
      P.fst ◁ (h ▷ unmop P.snd) := by
  exact (Eq.refl _).symm

instance : (twoSidedLinearTensorFunctor k C).Additive where
  map_add := by
    intros
    ext Z
    dsimp only [twoSidedLinearTensorFunctor]
    -- Evaluation makes additivity of the transported natural transformation pointwise.
    repeat' first | erw [NatTrans.comp_app] | erw [eqToHom_app]
    erw [Functor.map_add]
    repeat' first | erw [NatTrans.app_add] | erw [NatTrans.comp_app] | erw [eqToHom_app]
    simp only [Preadditive.add_comp, Preadditive.comp_add]

instance : (twoSidedLinearTensorFunctor k C).Linear k where
  map_smul := by
    intros
    ext Z
    dsimp only [twoSidedLinearTensorFunctor]
    -- Evaluation makes scalar multiplication of the transported transformation pointwise.
    repeat' first | erw [NatTrans.comp_app] | erw [eqToHom_app]
    erw [Functor.map_smul]
    repeat' first | erw [NatTrans.app_smul] | erw [NatTrans.comp_app] | erw [eqToHom_app]
    simp only [Linear.comp_smul, Linear.smul_comp]

instance (P : LinearTensor k C Cᴹᵒᵖ) :
    ((twoSidedLinearTensorFunctor k C).obj P).Additive where
  map_add := by
    intro Z Z' f g
    simp only [twoSidedLinearTensorFunctor_obj_map, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add]

/-- Each two-sided tensor summand is scalar-linear in the acted-on object. -/
instance (P : LinearTensor k C Cᴹᵒᵖ) :
    ((twoSidedLinearTensorFunctor k C).obj P).Linear k where
  map_smul := by
    intro Z Z' f a
    simp only [twoSidedLinearTensorFunctor_obj_map, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul]

/-- The total action of pure tensor morphisms is the corresponding threefold tensor. -/
theorem twoSidedLinearTensorFunctor_actionHom_tmul
    {P Q : LinearTensor k C Cᴹᵒᵖ} {Z Z' : C}
    (f : P.fst ⟶ Q.fst) (g : P.snd ⟶ Q.snd) (h : Z ⟶ Z') :
    ((twoSidedLinearTensorFunctor k C).map (LinearTensor.tmul f g : P ⟶ Q)).app Z ≫
        ((twoSidedLinearTensorFunctor k C).obj Q).map h =
      f ⊗ₘ (h ⊗ₘ g.unmop) := by
  rw [twoSidedLinearTensorFunctor_map_tmul_app, twoSidedLinearTensorFunctor_obj_map]
  simp only [tensorHom_def]
  rw [Category.assoc, ← whiskerLeft_comp, whisker_exchange]

section CoherenceProofs

/-- The two-sided action data before imposing its coherence identities. -/
@[instance_reducible, local instance] private noncomputable def twoSidedLinearTensorActionStruct :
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

/-- Composition for the two-sided action data. -/
private theorem twoSided_actionHom_comp
    {P Q R : LinearTensor k C Cᴹᵒᵖ} {Z Z' Z'' : C}
    (f₁ : P ⟶ Q) (f₂ : Q ⟶ R) (g₁ : Z ⟶ Z') (g₂ : Z' ⟶ Z'') :
    (f₁ ≫ f₂) ⊙ₗₘ (g₁ ≫ g₂) = (f₁ ⊙ₗₘ g₁) ≫ (f₂ ⊙ₗₘ g₂) := by
  two_sided_action
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [NatTrans.naturality_assoc]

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
      simpa only [unmop_tensorHom, Iso.app_hom,
        twoSidedTensorPairAssocIso_hom_app] using
        twoSidedTensorPairAssocIso_hom_naturality C f₁ f₂ g₁.unmop g₂.unmop h

/-- Naturality of the two-sided unit comparison. -/
private theorem twoSided_actionUnitIso_hom_naturality
    {Z Z' : C} (h : Z ⟶ Z') :
    (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom ≫ h =
      (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ⊴ₗ h ≫ (λₗ Z').hom :=
  (twoSidedTensorPairUnitIso C).hom.naturality h |>.symm

/-- Compatibility with tensoring a morphism on the left. -/
private theorem twoSided_whiskerLeft_actionHomLeft
    (P : LinearTensor k C Cᴹᵒᵖ) {Q Q' : LinearTensor k C Cᴹᵒᵖ}
    (f : Q ⟶ Q') (Z : C) :
    (P ◁ f) ⊵ₗ Z = (αₗ P Q Z).hom ≫ P ⊴ₗ (f ⊵ₗ Z) ≫ (αₗ P Q' Z).inv := by
  two_sided_action
  dsimp only [Iso.app]
  induction f using LinearTensor.hom_induction_on with
  | add f g hf hg => simp_all only [MonoidalPreadditive.whiskerLeft_add,
      Functor.map_add, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add]
  | tmul f g =>
    simp only [LinearTensor.whiskerLeft_tmul, twoSidedLinearTensorFunctor_map_tmul_app,
      twoSidedTensorPairAssocIso_hom_app, twoSidedTensorPairAssocIso_inv_app]
    simp only [twoSidedLinearTensorFunctor_obj_map, unmop_whiskerLeft]
    dsimp
    monoidal

/-- Compatibility with tensoring a morphism on the right. -/
private theorem twoSided_whiskerRight_actionHomLeft
    {P P' : LinearTensor k C Cᴹᵒᵖ} (Q : LinearTensor k C Cᴹᵒᵖ)
    (f : P ⟶ P') (Z : C) :
    (f ▷ Q) ⊵ₗ Z = (αₗ P Q Z).hom ≫ f ⊵ₗ (Q ⊙ₗ Z : C) ≫ (αₗ P' Q Z).inv := by
  two_sided_action
  dsimp only [Iso.app]
  induction f using LinearTensor.hom_induction_on with
  | add f g hf hg => simp_all only [MonoidalPreadditive.add_whiskerRight,
      Functor.map_add, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add]
  | tmul f g =>
    simp only [LinearTensor.tmul_whiskerRight, twoSidedLinearTensorFunctor_map_tmul_app,
      twoSidedTensorPairAssocIso_hom_app, twoSidedTensorPairAssocIso_inv_app]
    simp only [unmop_whiskerRight]
    dsimp
    monoidal

/-- The pentagon identity for two-sided tensoring. -/
private theorem twoSided_associator_actionHom
    (P Q R : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (α_ P Q R).hom ⊵ₗ Z ≫ (αₗ P (Q ⊗ R) Z).hom ≫ P ⊴ₗ (αₗ Q R Z).hom =
      (αₗ (P ⊗ Q) R Z).hom ≫ (αₗ P Q (R ⊙ₗ Z)).hom := by
  two_sided_action
  dsimp only [Iso.app]
  simp only [LinearTensor.associator_def, LinearTensor.isoMk,
    twoSidedLinearTensorFunctor_map_tmul_app, twoSidedTensorPairAssocIso_hom_app]
  simp only [twoSidedLinearTensorFunctor_obj_map,
    unmop_hom_associator]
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
  simp only [twoSidedLinearTensorFunctor_obj_map]
  dsimp
  monoidal

end CoherenceProofs

/-- The coherent left action of the linear tensor category by two-sided tensoring. -/
@[expose, instance_reducible] noncomputable def twoSidedLinearTensorAction :
    MonoidalLeftAction (LinearTensor k C Cᴹᵒᵖ) C where
  actionObj P Z := ((twoSidedLinearTensorFunctor k C).obj P).obj Z
  actionHomLeft f Z := ((twoSidedLinearTensorFunctor k C).map f).app Z
  actionHomRight P _ _ h := ((twoSidedLinearTensorFunctor k C).obj P).map h
  actionAssocIso P Q Z :=
    (twoSidedTensorPairAssocIso C P.fst Q.fst (unmop P.snd) (unmop Q.snd)).app Z
  actionUnitIso Z := (twoSidedTensorPairUnitIso C).app Z
  actionHom_comp := by exact twoSided_actionHom_comp k C
  actionAssocIso_hom_naturality := by exact twoSided_actionAssocIso_hom_naturality k C
  actionUnitIso_hom_naturality := by exact twoSided_actionUnitIso_hom_naturality k C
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
