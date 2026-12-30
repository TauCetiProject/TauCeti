/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.CurryingThree
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Transition
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.PairMonoid
import TauCeti.CategoryTheory.Adjunction.Mates

/- AI assistance: aided by Muse Spark and Codex; Claude also assisted. -/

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

/-- Reassociate the action on an object acted on by a fixed actor: the component of the bundled
action associator with the actor and the acted-on object fixed. -/
def actionRightTensorIso (B : C) (m : M) :
    tensorRight B ⋙ actionRight C m ≅ actionRight C (B ⊙ₗ m) :=
  ((Functor.flip₁₃Functor.mapIso (actionAssocNatIso C M)).app m).app B

@[simp]
theorem actionRightTensorIso_hom_app (B : C) (m : M) (X : C) :
    (actionRightTensorIso B m).hom.app X = (αₗ X B m).hom := by
  rfl

@[simp]
theorem actionRightTensorIso_inv_app (B : C) (m : M) (X : C) :
    (actionRightTensorIso B m).inv.app X = (αₗ X B m).inv := by
  rfl

variable {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- An exact pairing constructs a representing adjunction after acting on the source. -/
noncomputable def internalHomSourceTensorAdjunction (B B' : C) [ExactPairing B B'] :
    actionRight C (B ⊙ₗ m) ⊣ R ⋙ tensorRight B' :=
  ((ExactPairing.actionAdjunction inferInstance).comp adj).ofNatIsoLeft (actionRightTensorIso B m)

omit [MonoidalLeftAction C M] in
/-- The counit of the pairing adjunction is the evaluation of its internal Hom. -/
private theorem actionAdjunction_counit_app (B B' H : C) [P : ExactPairing B B'] :
    P.actionAdjunction.counit.app H = (α_ H B' B).hom ≫ H ◁ ε_ B B' ≫ (ρ_ H).hom := by
  rw [← internalHomEval_eq_counit_app, ExactPairing.internalHomEval_actionAdjunction]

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
    actionAdjunction_counit_app]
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

/-- Evaluating the comparison induced by `t` is precomposition with `t`. -/
private theorem eval_map {a b : M} {P Q : M ⥤ C}
    (p : actionRight C a ⊣ P) (q : actionRight C b ⊣ Q) (t : b ⟶ a) (n : M) :
    (internalHomMap p q (G := 𝟭 M) t).app n ⊵ₗ b ≫ internalHomEval q n =
      P.obj n ⊴ₗ t ≫ internalHomEval p n := by
  simpa using internalHomMap_app_eval p q (G := 𝟭 M) t n

section Naturality

variable {D : C} [HasRightDual B] [HasRightDual D]

/-- In the tensor presentation, precomposition with an actor morphism acts by its right mate. -/
theorem internalHomMap_sourceTensor_actor (f : B ⟶ D) (n : M) :
    (internalHomMap (internalHomSourceTensorAdjunction adj D Dᘁ)
      (internalHomSourceTensorAdjunction adj B Bᘁ) (G := 𝟭 M) (f ⊵ₗ m)).app n =
        R.obj n ◁ fᘁ := by
  apply internalHom_hom_ext (internalHomSourceTensorAdjunction adj B Bᘁ)
  refine (eval_map (internalHomSourceTensorAdjunction adj D Dᘁ)
    (internalHomSourceTensorAdjunction adj B Bᘁ) (f ⊵ₗ m) n).trans ?_
  rw [internalHomEval_sourceTensorAdjunction, internalHomEval_sourceTensorAdjunction,
    actionHomRight_actionHomLeft_assoc, actionHomLeft_action_assoc]
  simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
    Iso.hom_inv_id_assoc]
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
  let ev : tensorRight B' ⋙ tensorRight B ⟶ 𝟭 C :=
    (inferInstance : ExactPairing B B').actionAdjunction.counit
  have hev (H : C) : ev.app H = (α_ H B' B).hom ≫ H ◁ ε_ B B' ≫ (ρ_ H).hom :=
    actionAdjunction_counit_app B B' H
  have hEval : f ⊵ₗ m' ≫ internalHomEval adj' n = R.obj n ⊴ₗ t ≫ internalHomEval adj n :=
    eval_map adj adj' t n
  have hAssoc :
      (R.obj n ⊗ B') ⊴ₗ B ⊴ₗ t ≫ (αₗ (R.obj n ⊗ B') B m).inv =
      (αₗ (R.obj n ⊗ B') B m').inv ≫ ((R.obj n ⊗ B') ⊗ B) ⊴ₗ t := by
    simp
  have hCounit :
      ((f ▷ B') ▷ B) ≫ ev.app (R'.obj n) = ev.app (R.obj n) ≫ f :=
    ev.naturality f
  apply internalHom_hom_ext (internalHomSourceTensorAdjunction adj' B B')
  refine (eval_map (internalHomSourceTensorAdjunction adj B B')
    (internalHomSourceTensorAdjunction adj' B B') (B ⊴ₗ t) n).trans ?_
  rw [internalHomEval_sourceTensorAdjunction, internalHomEval_sourceTensorAdjunction,
    ← hev, ← hev, actionHomLeft_action_assoc]
  simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
    Iso.hom_inv_id_assoc]
  change (R.obj n ⊗ B') ⊴ₗ B ⊴ₗ t ≫ (αₗ (R.obj n ⊗ B') B m).inv ≫
      ev.app (R.obj n) ⊵ₗ m ≫ internalHomEval adj n =
    (αₗ (R.obj n ⊗ B') B m').inv ≫ ((f ▷ B') ▷ B) ⊵ₗ m' ≫
      ev.app (R'.obj n) ⊵ₗ m' ≫ internalHomEval adj' n
  rw [reassoc_of% hAssoc, action_exchange_assoc, ← comp_actionHomLeft_assoc, hCounit,
    comp_actionHomLeft_assoc, hEval]
  rfl

end Naturality

/-- Comparing internal Homs commutes with changing the chosen representatives, by the coherence of
mates with conjugates applied to the square of `t` with identity sides. -/
private theorem map_rightAdjointUniq {a b : M} {P P' Q Q' : M ⥤ C}
    (p : actionRight C a ⊣ P) (p' : actionRight C a ⊣ P')
    (q : actionRight C b ⊣ Q) (q' : actionRight C b ⊣ Q') (t : b ⟶ a) (n : M) :
    (internalHomMap p q (G := 𝟭 M) t).app n ≫ (Adjunction.rightAdjointUniq q q').hom.app n =
      (Adjunction.rightAdjointUniq p p').hom.app n ≫
        (internalHomMap p' q' (G := 𝟭 M) t).app n := by
  have h := (Adjunction.whiskerLeft_eq_whiskerRight_iff_mateEquiv p p' q' q
    (f := 𝟙 _) (g := 𝟙 _) (c := actionRightSquare C (G := 𝟭 M) t)
    (s := actionRightSquare C (G := 𝟭 M) t)).1
      (by ext X; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have hn := congrArg (fun φ ↦ φ.app n) h
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, Functor.id_map,
    Functor.id_obj] at hn
  simpa only [internalHomMap_app, Adjunction.rightAdjointUniq, conjugateIsoEquiv_apply_hom,
    Iso.refl_hom] using hn.symm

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
      (α_ H (unitDual (C := C)) (𝟙_ C)).hom ≫ H ◁ ε_ (𝟙_ C) (unitDual (C := C)) ≫ (ρ_ H).hom =
        (ρ_ H).hom := by
  rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc,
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
  refine (eval_map adj one (λₗ m).hom n).trans ?_
  rw [internalHomEval_sourceTensorAdjunction, actionHomLeft_action_assoc]
  simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
    Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc, unitDual_contraction, rightUnitor_actionHom, Category.assoc,
    Iso.inv_hom_id_assoc]

end Unit

section Tensor

variable (B D : C) [HasRightDual B] [HasRightDual D] [HasRightDual (B ⊗ D)]

private theorem tensorDual_contraction (H : C) :
    (((α_ H Dᘁ Bᘁ).hom ≫ H ◁ (rightDualTensorIso B D).inv) ▷ (B ⊗ D)) ≫
      ((α_ H (B ⊗ D)ᘁ (B ⊗ D)).hom ≫ H ◁ ε_ (B ⊗ D) (B ⊗ D)ᘁ ≫ (ρ_ H).hom) =
    (α_ ((H ⊗ Dᘁ) ⊗ Bᘁ) B D).inv ≫
      ((α_ (H ⊗ Dᘁ) Bᘁ B).hom ≫ (H ⊗ Dᘁ) ◁ ε_ B Bᘁ ≫ (ρ_ (H ⊗ Dᘁ)).hom) ▷ D ≫
        (α_ H Dᘁ D).hom ≫ H ◁ ε_ D Dᘁ ≫ (ρ_ H).hom := by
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
  refine (eval_map nested direct (αₗ B D m).hom n).trans ?_
  simp only [nested, direct, internalHomEval_sourceTensorAdjunction,
    Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj]
  rw [actionHomLeft_action_assoc, Iso.hom_inv_id_assoc,
    ← associator_actionHom_inv_hom_assoc, Iso.hom_inv_id_assoc,
    actionHomLeft_action_assoc, Iso.hom_inv_id_assoc,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc,
    tensorDual_contraction]
  simp only [Category.assoc]

end Tensor

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
