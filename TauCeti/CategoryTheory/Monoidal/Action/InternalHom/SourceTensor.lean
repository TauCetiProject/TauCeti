/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Transition
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/- AI assistance: aided by Muse Spark and Codex. -/

/-!
# Tensoring the source of a represented internal Hom

In a monoidal left action, if the action on `m` has a specified right adjoint, tensoring `m`
on the left with one actor admitting an exact pairing produces another represented internal Hom.
The new representing object is the old one tensored on the right by the paired object.
This is the first-variable comparison of Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*,
Lemma 7.9.4, equation (7.26).
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Reassociate the action on an object acted on by a fixed actor. -/
def actionRightTensorIso (B : C) (m : M) :
    tensorRight B ⋙ actionRight C m ≅ actionRight C (B ⊙ₗ m) :=
  NatIso.ofComponents (fun X ↦ αₗ X B m) (by
    intro X Y f
    change (f ▷ B) ⊵ₗ m ≫ (αₗ Y B m).hom =
      (αₗ X B m).hom ≫ f ⊵ₗ (B ⊙ₗ m)
    rw [whiskerRight_actionHomLeft]
    simp)

@[simp]
theorem actionRightTensorIso_inv_app (B : C) (m : M) (X : C) :
    (actionRightTensorIso B m).inv.app X = (αₗ X B m).inv := by
  rfl

variable {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- An exact pairing constructs a representing adjunction after acting on the source. -/
noncomputable def internalHomSourceTensorAdjunction (B B' : C) [ExactPairing B B'] :
    actionRight C (B ⊙ₗ m) ⊣ R ⋙ tensorRight B' :=
  ((tensorRightAdjunction B B').comp adj).ofNatIsoLeft (actionRightTensorIso B m)

private theorem tensorRightCounit (B B' H : C) [ExactPairing B B'] :
    (tensorRightAdjunction B B').counit.app H =
      (α_ H B' B).hom ≫ H ◁ ε_ B B' ≫ (ρ_ H).hom := by
  rw [← Adjunction.homEquiv_symm_id]
  simp [tensorRightAdjunction, tensorRightHomEquiv]

/-- The transported evaluation contracts the actor with its paired object, then evaluates at the
original source. -/
@[reassoc]
theorem internalHomEval_sourceTensorAdjunction (B B' : C) [ExactPairing B B'] (n : M) :
    internalHomEval (internalHomSourceTensorAdjunction adj B B') n =
      (αₗ (R.obj n ⊗ B') B m).inv ≫
        (((α_ (R.obj n) B' B).hom ≫ R.obj n ◁ ε_ B B' ≫ (ρ_ (R.obj n)).hom) ⊵ₗ m) ≫
          internalHomEval adj n := by
  simp only [internalHomEval_eq_counit_app, internalHomSourceTensorAdjunction,
    Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerLeft_app, Adjunction.comp_counit_app,
    tensorRightCounit]
  rfl

variable {B B' : C} [ExactPairing B B'] {S : M ⥤ C}
  (adjS : actionRight C (B ⊙ₗ m) ⊣ S)

/-- Any chosen representative of the acted-on source agrees with the one from the pairing. -/
noncomputable def internalHomSourceTensorIso : S ≅ R ⋙ tensorRight B' :=
  Adjunction.rightAdjointUniq adjS (internalHomSourceTensorAdjunction adj B B')

/-- The forward source-tensor comparison respects evaluation. -/
@[reassoc]
theorem internalHomSourceTensorIso_hom_eval (n : M) :
    (internalHomSourceTensorIso adj adjS (B' := B')).hom.app n ⊵ₗ (B ⊙ₗ m) ≫
      internalHomEval (internalHomSourceTensorAdjunction adj B B') n =
        internalHomEval adjS n := by
  simp only [internalHomSourceTensorIso, internalHomEval_eq_counit_app]
  exact Adjunction.rightAdjointUniq_hom_app_counit adjS
    (internalHomSourceTensorAdjunction adj B B') n

/-- The inverse source-tensor comparison respects evaluation. -/
@[reassoc]
theorem internalHomSourceTensorIso_inv_eval (n : M) :
    (internalHomSourceTensorIso adj adjS (B' := B')).inv.app n ⊵ₗ (B ⊙ₗ m) ≫
      internalHomEval adjS n =
        internalHomEval (internalHomSourceTensorAdjunction adj B B') n := by
  simp only [internalHomSourceTensorIso, internalHomEval_eq_counit_app]
  rw [Adjunction.rightAdjointUniq_inv_app]
  exact Adjunction.rightAdjointUniq_hom_app_counit
    (internalHomSourceTensorAdjunction adj B B') adjS n

/-- The source-tensor comparison is natural in the target of the internal Hom. -/
@[reassoc]
theorem internalHomSourceTensorIso_hom_naturality {n n' : M} (f : n ⟶ n') :
    S.map f ≫ (internalHomSourceTensorIso adj adjS (B' := B')).hom.app n' =
      (internalHomSourceTensorIso adj adjS (B' := B')).hom.app n ≫ R.map f ▷ B' :=
  (internalHomSourceTensorIso adj adjS (B' := B')).hom.naturality f

omit [MonoidalLeftAction C M] in
private theorem comp_tensorRight_obj (F : M ⥤ C) (B : C) (n : M) :
    (F ⋙ tensorRight B).obj n = F.obj n ⊗ B := rfl

section Naturality

variable {D : C} [HasRightDual B] [HasRightDual D]

/-- In the tensor presentation, precomposition with an actor morphism acts by its right mate. -/
theorem internalHomMap_sourceTensor_actor (f : B ⟶ D) (n : M) :
    (internalHomMap (internalHomSourceTensorAdjunction adj D Dᘁ)
      (internalHomSourceTensorAdjunction adj B Bᘁ) (G := 𝟭 M) (f ⊵ₗ m)).app n =
        R.obj n ◁ fᘁ := by
  apply internalHom_hom_ext (internalHomSourceTensorAdjunction adj B Bᘁ)
  refine (internalHomMap_app_eval (internalHomSourceTensorAdjunction adj D Dᘁ)
    (internalHomSourceTensorAdjunction adj B Bᘁ) (G := 𝟭 M) (f ⊵ₗ m) n).trans ?_
  simp only [Functor.id_obj, Functor.id_map, Functor.LaxLeftLinear.id_μₗ, Category.id_comp]
  rw [internalHomEval_sourceTensorAdjunction, internalHomEval_sourceTensorAdjunction,
    actionHomRight_actionHomLeft_assoc, actionHomLeft_action_assoc]
  simp only [comp_tensorRight_obj, Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc]
  congr 3
  rw [associator_naturality_right_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, rightAdjointMate_comp_evaluation]

omit [HasRightDual B] in
/-- Precomposition in the original source whiskers the internal-Hom map by the paired object. -/
theorem internalHomMap_sourceTensor_source {m' : M} {R' : M ⥤ C}
    (adj' : actionRight C m' ⊣ R') (t : m' ⟶ m) (n : M) :
    (internalHomMap (internalHomSourceTensorAdjunction adj B B')
      (internalHomSourceTensorAdjunction adj' B B') (G := 𝟭 M) (B ⊴ₗ t)).app n =
        (internalHomMap adj adj' (G := 𝟭 M) t).app n ▷ B' := by
  let f := (internalHomMap adj adj' (G := 𝟭 M) t).app n
  let ev := (tensorRightAdjunction B B').counit
  have hEval : f ⊵ₗ m' ≫ internalHomEval adj' n = R.obj n ⊴ₗ t ≫ internalHomEval adj n := by
    simpa [f] using internalHomMap_app_eval adj adj' (G := 𝟭 M) t n
  have hAssoc :
      (R.obj n ⊗ B') ⊴ₗ B ⊴ₗ t ≫ (αₗ (R.obj n ⊗ B') B m).inv =
      (αₗ (R.obj n ⊗ B') B m').inv ≫ ((R.obj n ⊗ B') ⊗ B) ⊴ₗ t := by
    simp
  have hCounit :
      ((f ▷ B') ▷ B) ≫ ev.app (R'.obj n) = ev.app (R.obj n) ≫ f :=
    ev.naturality f
  apply internalHom_hom_ext (internalHomSourceTensorAdjunction adj' B B')
  refine (internalHomMap_app_eval (internalHomSourceTensorAdjunction adj B B')
    (internalHomSourceTensorAdjunction adj' B B') (G := 𝟭 M) (B ⊴ₗ t) n).trans ?_
  simp only [Functor.id_obj, Functor.id_map, Functor.LaxLeftLinear.id_μₗ, Category.id_comp]
  rw [internalHomEval_sourceTensorAdjunction, internalHomEval_sourceTensorAdjunction,
    ← tensorRightCounit, ← tensorRightCounit, actionHomLeft_action_assoc]
  simp only [comp_tensorRight_obj, Iso.hom_inv_id_assoc]
  change (R.obj n ⊗ B') ⊴ₗ B ⊴ₗ t ≫ (αₗ (R.obj n ⊗ B') B m).inv ≫
      ev.app (R.obj n) ⊵ₗ m ≫ internalHomEval adj n =
    (αₗ (R.obj n ⊗ B') B m').inv ≫ ((f ▷ B') ▷ B) ⊵ₗ m' ≫
      ev.app (R'.obj n) ⊵ₗ m' ≫ internalHomEval adj' n
  rw [reassoc_of% hAssoc, action_exchange_assoc, ← comp_actionHomLeft_assoc, hCounit,
    comp_actionHomLeft_assoc, hEval]
  rfl

end Naturality


private theorem eval_map {a b : M} {P Q : M ⥤ C}
    (p : actionRight C a ⊣ P) (q : actionRight C b ⊣ Q) (t : b ⟶ a) (n : M) :
    (internalHomMap p q (G := 𝟭 M) t).app n ⊵ₗ b ≫ internalHomEval q n =
      P.obj n ⊴ₗ t ≫ internalHomEval p n := by
  simpa using internalHomMap_app_eval p q (G := 𝟭 M) t n

private theorem eval_rightAdjointUniq {a : M} {P Q : M ⥤ C}
    (p : actionRight C a ⊣ P) (q : actionRight C a ⊣ Q) (n : M) :
    (Adjunction.rightAdjointUniq p q).hom.app n ⊵ₗ a ≫ internalHomEval q n =
      internalHomEval p n := by
  simp only [internalHomEval_eq_counit_app]
  exact Adjunction.rightAdjointUniq_hom_app_counit p q n

private theorem map_rightAdjointUniq {a b : M} {P P' Q Q' : M ⥤ C}
    (p : actionRight C a ⊣ P) (p' : actionRight C a ⊣ P')
    (q : actionRight C b ⊣ Q) (q' : actionRight C b ⊣ Q') (t : b ⟶ a) (n : M) :
    (internalHomMap p q (G := 𝟭 M) t).app n ≫ (Adjunction.rightAdjointUniq q q').hom.app n =
      (Adjunction.rightAdjointUniq p p').hom.app n ≫
        (internalHomMap p' q' (G := 𝟭 M) t).app n := by
  apply internalHom_hom_ext q'
  simp only [comp_actionHomLeft_assoc, eval_rightAdjointUniq, eval_map]
  rw [← action_exchange_assoc, eval_rightAdjointUniq]

/-- Naturality in the actor for independently chosen internal-Hom representatives. -/
theorem internalHomSourceTensorIso_hom_actor {B D : C} [HasRightDual B] [HasRightDual D]
    {S T : M ⥤ C} (adjS : actionRight C (B ⊙ₗ m) ⊣ S)
    (adjT : actionRight C (D ⊙ₗ m) ⊣ T) (f : B ⟶ D) (n : M) :
    (internalHomMap adjT adjS (G := 𝟭 M) (f ⊵ₗ m)).app n ≫
        (internalHomSourceTensorIso adj adjS (B' := Bᘁ)).hom.app n =
      (internalHomSourceTensorIso adj adjT (B' := Dᘁ)).hom.app n ≫ R.obj n ◁ fᘁ := by
  simpa only [internalHomSourceTensorIso, internalHomMap_sourceTensor_actor] using
    map_rightAdjointUniq adjT (internalHomSourceTensorAdjunction adj D Dᘁ)
      adjS (internalHomSourceTensorAdjunction adj B Bᘁ) (f ⊵ₗ m) n

/-- Naturality in the original source for independently chosen internal-Hom representatives. -/
theorem internalHomSourceTensorIso_hom_source {m' : M} {R' S' : M ⥤ C}
    (adj' : actionRight C m' ⊣ R') (adjS' : actionRight C (B ⊙ₗ m') ⊣ S')
    (t : m' ⟶ m) (n : M) :
    (internalHomMap adjS adjS' (G := 𝟭 M) (B ⊴ₗ t)).app n ≫
        (internalHomSourceTensorIso adj' adjS' (B' := B')).hom.app n =
      (internalHomSourceTensorIso adj adjS (B' := B')).hom.app n ≫
        (internalHomMap adj adj' (G := 𝟭 M) t).app n ▷ B' := by
  simpa only [internalHomSourceTensorIso, internalHomMap_sourceTensor_source] using
    map_rightAdjointUniq adjS (internalHomSourceTensorAdjunction adj B B')
      adjS' (internalHomSourceTensorAdjunction adj' B B') (B ⊴ₗ t) n

section Unit

variable [RightRigidCategory C]

private abbrev unitDual : C := (RightRigidCategory.rightDual (𝟙_ C)).rightDual

private theorem unitDual_contraction (H : C) :
    (((ρ_ H).inv ≫ H ◁ (rightDualUnitIso C).inv) ▷ (𝟙_ C)) ≫
      (tensorRightAdjunction (𝟙_ C) (unitDual (C := C))).counit.app H = (ρ_ H).hom := by
  rw [tensorRightCounit, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc]
  have he := CategoryTheory.ExactPairing.rightDualIso_inv_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  rw [← rightDualUnitIso_inv, TauCeti.ExactPairing.unit_evaluation] at he
  rw [he]
  monoidal

/-- Acting by the unit induces the inverse right unitor followed by the inverse of the comparison
between the chosen dual of the unit and the unit. -/
theorem internalHomMap_sourceTensor_unit (n : M) :
    (internalHomMap adj
      (internalHomSourceTensorAdjunction adj (𝟙_ C)
        (RightRigidCategory.rightDual (𝟙_ C)).rightDual) (G := 𝟭 M) (λₗ m).hom).app n =
      (ρ_ (R.obj n)).inv ≫ R.obj n ◁ (rightDualUnitIso C).inv := by
  let one := internalHomSourceTensorAdjunction adj (𝟙_ C) (unitDual (C := C))
  apply internalHom_hom_ext one
  refine (internalHomMap_app_eval adj one (G := 𝟭 M) (λₗ m).hom n).trans ?_
  simp only [Functor.id_obj, Functor.id_map, Functor.LaxLeftLinear.id_μₗ, Category.id_comp]
  rw [internalHomEval_sourceTensorAdjunction, ← tensorRightCounit, actionHomLeft_action_assoc]
  simp only [comp_tensorRight_obj, Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc, unitDual_contraction, rightUnitor_actionHom, Category.assoc,
    Iso.inv_hom_id_assoc]

end Unit

section Tensor

variable (B D : C) [HasRightDual B] [HasRightDual D] [HasRightDual (B ⊗ D)]

private theorem tensorDual_contraction (H : C) :
    (((α_ H Dᘁ Bᘁ).hom ≫ H ◁ (rightDualTensorIso B D).inv) ▷ (B ⊗ D)) ≫
      (tensorRightAdjunction (B ⊗ D) (B ⊗ D)ᘁ).counit.app H =
    (α_ ((H ⊗ Dᘁ) ⊗ Bᘁ) B D).inv ≫
      ((tensorRightAdjunction B Bᘁ).counit.app (H ⊗ Dᘁ)) ▷ D ≫
        (tensorRightAdjunction D Dᘁ).counit.app H := by
  simp only [tensorRightCounit]
  rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation,
    CategoryTheory.ExactPairing.tensor_evaluation_eq_comp]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- The two-actor comparison uses the action associator and reverses the dual factors:
the iterated representative is `(R.obj n ⊗ Dᘁ) ⊗ Bᘁ`. -/
theorem internalHomMap_sourceTensor_tensor (n : M) :
    (internalHomMap
      (internalHomSourceTensorAdjunction (internalHomSourceTensorAdjunction adj D Dᘁ) B Bᘁ)
      (internalHomSourceTensorAdjunction adj (B ⊗ D) (B ⊗ D)ᘁ)
      (G := 𝟭 M) (αₗ B D m).hom).app n =
    (α_ (R.obj n) Dᘁ Bᘁ).hom ≫ R.obj n ◁ (rightDualTensorIso B D).inv := by
  let nested :=
    internalHomSourceTensorAdjunction (internalHomSourceTensorAdjunction adj D Dᘁ) B Bᘁ
  let direct := internalHomSourceTensorAdjunction adj (B ⊗ D) (B ⊗ D)ᘁ
  apply internalHom_hom_ext direct
  refine (internalHomMap_app_eval nested direct (G := 𝟭 M) (αₗ B D m).hom n).trans ?_
  simp only [Functor.id_obj, Functor.id_map, Functor.LaxLeftLinear.id_μₗ, Category.id_comp]
  simp only [nested, direct, internalHomEval_sourceTensorAdjunction, ← tensorRightCounit,
    comp_tensorRight_obj]
  rw [actionHomLeft_action_assoc, Iso.hom_inv_id_assoc,
    ← associator_actionHom_inv_hom_assoc, Iso.hom_inv_id_assoc,
    actionHomLeft_action_assoc, Iso.hom_inv_id_assoc,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc,
    tensorDual_contraction]
  simp only [Category.assoc]

end Tensor

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
