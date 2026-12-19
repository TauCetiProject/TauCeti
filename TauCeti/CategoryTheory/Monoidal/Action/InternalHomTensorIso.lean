/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomTensorStrength
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tensor isomorphisms for represented internal Homs

A dual pair provides adjoint tensor and action functors. Uniqueness of right adjoints
then identifies tensoring a represented internal Hom with the internal Hom into an
acted-on target. This is the tensor isomorphism of EGNO Lemma 7.9.4, equation (7.25),
for any supplied representing adjunction and exact pairing.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

private noncomputable def actionTensorLeftIso (m : M) (Y : C) :
    tensorLeft Y ⋙ actionRight C m ≅ actionRight C m ⋙ actionLeft M Y :=
  NatIso.ofComponents (fun T => αₗ Y T m) (fun {T T'} f => by
    change (Y ◁ f) ⊵ₗ m ≫ (αₗ Y T' m).hom =
      (αₗ Y T m).hom ≫ Y ⊴ₗ f ⊵ₗ m
    simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- An exact pairing supplies a natural tensor isomorphism for represented internal Homs. -/
noncomputable def internalHomTensorIsoOfExactPairing (X Y : C) [ExactPairing X Y] :
    R ⋙ tensorLeft X ≅ actionLeft M X ⋙ R :=
  ((tensorLeftAdjunction X Y).comp adj).ofNatIsoLeft (actionTensorLeftIso m Y)
    |>.rightAdjointUniq (adj.comp (actionLeftAdjunction X Y))

/-- A right dual supplies the natural tensor isomorphism for a represented internal Hom. -/
noncomputable def internalHomTensorIso (X : C) [HasRightDual X] :
    R ⋙ tensorLeft X ≅ actionLeft M X ⋙ R :=
  internalHomTensorIsoOfExactPairing adj X Xᘁ

private noncomputable def actionTensorRightIso (m : M) (X : C) :
    tensorRight X ⋙ actionRight C m ≅ actionRight C (X ⊙ₗ m) :=
  NatIso.ofComponents (fun T => αₗ T X m) (fun {T T'} f => by
    change (f ▷ X) ⊵ₗ m ≫ (αₗ T' X m).hom =
      (αₗ T X m).hom ≫ f ⊵ₗ (X ⊙ₗ m)
    simp only [whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Acting on the source of a represented internal Hom preserves representability. -/
noncomputable def internalHomActionAdjunctionOfExactPairing (X Y : C) [ExactPairing X Y] :
    actionRight C (X ⊙ₗ m) ⊣ R ⋙ tensorRight Y :=
  ((tensorRightAdjunction X Y).comp adj).ofNatIsoLeft (actionTensorRightIso m X)

/-- The representing object for an acted-on source is the original internal Hom tensored
on the right with the paired dual. This is EGNO Lemma 7.9.4, equation (7.26). -/
noncomputable def internalHomActionIsoOfExactPairing (X Y : C) [ExactPairing X Y]
    {S : M ⥤ C} (adj' : actionRight C (X ⊙ₗ m) ⊣ S) : S ≅ R ⋙ tensorRight Y :=
  adj'.rightAdjointUniq (internalHomActionAdjunctionOfExactPairing adj X Y)

/-- The Hom-set isomorphism for an acted-on target, EGNO Lemma 7.9.4, equation (7.24). -/
noncomputable def internalHomUnitHomEquivOfExactPairing (X Y : C) [ExactPairing X Y] (n : M) :
    (m ⟶ X ⊙ₗ n) ≃ (𝟙_ C ⟶ X ⊗ R.obj n) :=
  ((λₗ m).symm.homCongr (Iso.refl _)).trans ((adj.homEquiv _ _).trans
    ((Iso.refl _).homCongr ((internalHomTensorIsoOfExactPairing adj X Y).app n).symm))

private theorem tensorLeftAdjunction_counit_app (X Y A : C) [ExactPairing X Y] :
    (tensorLeftAdjunction X Y).counit.app A =
      (α_ Y X A).inv ≫ ε_ X Y ▷ A ≫ (λ_ A).hom := by
  rw [← Adjunction.homEquiv_symm_id, tensorLeftAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  change (tensorLeftHomEquiv (X ⊗ A) X Y A).symm (𝟙 _) = _
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, whiskerLeft_id, Category.id_comp]

/-- The natural tensor isomorphism is the canonical comparison obtained by transposing
acted-on evaluation. In particular that comparison is invertible under an exact pairing. -/
theorem internalHomTensorIsoOfExactPairing_hom_app (X Y : C) [ExactPairing X Y] (n : M) :
    (internalHomTensorIsoOfExactPairing adj X Y).hom.app n =
      internalHomTensorStrength adj X n := by
  let a := ((tensorLeftAdjunction X Y).comp adj).ofNatIsoLeft (actionTensorLeftIso m Y)
  let b := adj.comp (actionLeftAdjunction (M := M) X Y)
  change (a.rightAdjointUniq b).hom.app n = internalHomTensorStrength adj X n
  apply (b.homEquiv _ n).symm.injective
  rw [Adjunction.homEquiv_symm_rightAdjointUniq_hom_app]
  simp only [b, Adjunction.comp_homEquiv]
  let e : (Y ⊙ₗ (X ⊗ R.obj n) ⊙ₗ m ⟶ n) ≃
      ((X ⊗ R.obj n) ⊙ₗ m ⟶ X ⊙ₗ n) :=
    (actionLeftAdjunction (M := M) X Y).homEquiv _ _
  let d : ((X ⊗ R.obj n) ⊙ₗ m ⟶ X ⊙ₗ n) ≃
      (X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n)) := adj.homEquiv _ _
  have hd (f : X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n)) :
      d.symm f = f ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ n) := by
    rw [internalHomEval_eq_counit_app]
    exact adj.homEquiv_counit _ _ f
  have he (f : (X ⊗ R.obj n) ⊙ₗ m ⟶ X ⊙ₗ n) :
      e.symm f = Y ⊴ₗ f ≫ actionPairingCounit X Y n := by
    rw [← actionLeftAdjunction_counit_app]
    exact (actionLeftAdjunction (M := M) X Y).homEquiv_counit _ _ f
  change a.counit.app n = (e.trans d).symm (internalHomTensorStrength adj X n)
  rw [Equiv.symm_trans_apply, hd, he]
  rw [internalHomTensorStrength_eval, actionHomRight_comp, Category.assoc,
    actionPairingCounit_naturality, ← Category.assoc, actionPairingCounit_tensor]
  dsimp only [a, Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [Adjunction.comp_counit_app, ← internalHomEval_eq_counit_app]
  simp only [actionTensorLeftIso, Functor.comp_obj]
  change (αₗ Y (X ⊗ R.obj n) m).inv ≫
      (tensorLeftAdjunction X Y).counit.app (R.obj n) ⊵ₗ m ≫ internalHomEval adj n = _
  rw [tensorLeftAdjunction_counit_app]
  simp only [Category.assoc]

/-- The canonical comparison is invertible whenever its acting object has a paired dual. -/
theorem internalHomTensorStrength_isIso_of_exactPairing (X Y : C) [ExactPairing X Y] (n : M) :
    IsIso (internalHomTensorStrength adj X n) := by
  rw [← internalHomTensorIsoOfExactPairing_hom_app adj X Y n, ← Iso.app_hom]
  exact (internalHomTensorIsoOfExactPairing adj X Y).app n |>.isIso_hom

/-- A right dual makes the canonical internal-Hom tensor comparison invertible. -/
instance internalHomTensorStrength_isIso (X : C) [HasRightDual X] (n : M) :
    IsIso (internalHomTensorStrength adj X n) :=
  internalHomTensorStrength_isIso_of_exactPairing adj X Xᘁ n

/-- The right-dual tensor isomorphism has the canonical tensor comparison as its component. -/
theorem internalHomTensorIso_hom_app (X : C) [HasRightDual X] (n : M) :
    (internalHomTensorIso adj X).hom.app n = internalHomTensorStrength adj X n := by
  exact internalHomTensorIsoOfExactPairing_hom_app adj X Xᘁ n

/-- The unit-source Hom-set equivalence transposes the action unitor and then uses the
inverse of the canonical tensor comparison. -/
theorem internalHomUnitHomEquivOfExactPairing_apply (X Y : C) [ExactPairing X Y] (n : M)
    (f : m ⟶ X ⊙ₗ n) :
    internalHomUnitHomEquivOfExactPairing adj X Y n f =
      adj.homEquiv (𝟙_ C) (X ⊙ₗ n) ((λₗ m).hom ≫ f) ≫
        (internalHomTensorIsoOfExactPairing adj X Y).inv.app n := by
  let u : (m ⟶ X ⊙ₗ n) ≃ ((𝟙_ C) ⊙ₗ m ⟶ X ⊙ₗ n) :=
    (λₗ m).symm.homCongr (Iso.refl _)
  let d : ((𝟙_ C) ⊙ₗ m ⟶ X ⊙ₗ n) ≃ (𝟙_ C ⟶ R.obj (X ⊙ₗ n)) := adj.homEquiv _ _
  let e : (𝟙_ C ⟶ R.obj (X ⊙ₗ n)) ≃ (𝟙_ C ⟶ X ⊗ R.obj n) :=
    (Iso.refl _).homCongr ((internalHomTensorIsoOfExactPairing adj X Y).app n).symm
  change (u.trans (d.trans e)) f = _
  rw [Equiv.trans_apply, Equiv.trans_apply]
  have hu : u f = (λₗ m).hom ≫ f := by
    simp only [u, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  have he (q : 𝟙_ C ⟶ R.obj (X ⊙ₗ n)) :
      e q = q ≫ (internalHomTensorIsoOfExactPairing adj X Y).inv.app n := by
    let z : X ⊗ R.obj n ≅ R.obj (X ⊙ₗ n) :=
      (internalHomTensorIsoOfExactPairing adj X Y).app n
    change ((Iso.refl (𝟙_ C)).homCongr z.symm) q = _
    simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.symm_hom]
    exact congrArg (q ≫ ·) (Iso.app_inv _ n)
  rw [hu, he]
  rfl

/-- The unit-source Hom-set equivalence is natural in the acted-on target. -/
theorem internalHomUnitHomEquivOfExactPairing_naturality (X Y : C) [ExactPairing X Y]
    {n n' : M} (f : m ⟶ X ⊙ₗ n) (g : n ⟶ n') :
    internalHomUnitHomEquivOfExactPairing adj X Y n' (f ≫ X ⊴ₗ g) =
      internalHomUnitHomEquivOfExactPairing adj X Y n f ≫ X ◁ R.map g := by
  have h := (internalHomTensorIsoOfExactPairing adj X Y).inv.naturality g
  change R.map (X ⊴ₗ g) ≫ (internalHomTensorIsoOfExactPairing adj X Y).inv.app n' =
    (internalHomTensorIsoOfExactPairing adj X Y).inv.app n ≫ X ◁ R.map g at h
  let k : (𝟙_ C) ⊙ₗ m ⟶ X ⊙ₗ n := (λₗ m).hom ≫ f
  have hk := adj.homEquiv_naturality_right k (X ⊴ₗ g)
  change adj.homEquiv (𝟙_ C) (X ⊙ₗ n') (k ≫ X ⊴ₗ g) =
    adj.homEquiv (𝟙_ C) (X ⊙ₗ n) k ≫ R.map (X ⊴ₗ g) at hk
  have hp := congrArg (fun q : (𝟙_ C) ⊙ₗ m ⟶ X ⊙ₗ n' =>
    adj.homEquiv (𝟙_ C) (X ⊙ₗ n') q) (Category.assoc (λₗ m).hom f (X ⊴ₗ g)).symm
  have hp' := hp.trans hk
  rw [internalHomUnitHomEquivOfExactPairing_apply,
    internalHomUnitHomEquivOfExactPairing_apply]
  let t : 𝟙_ C ⟶ R.obj (X ⊙ₗ n) := adj.homEquiv (𝟙_ C) (X ⊙ₗ n) k
  let i : R.obj (X ⊙ₗ n) ⟶ X ⊗ R.obj n :=
    (internalHomTensorIsoOfExactPairing adj X Y).inv.app n
  let i' : R.obj (X ⊙ₗ n') ⟶ X ⊗ R.obj n' :=
    (internalHomTensorIsoOfExactPairing adj X Y).inv.app n'
  have hi : R.map (X ⊴ₗ g) ≫ i' = i ≫ X ◁ R.map g := h
  have ht : (t ≫ R.map (X ⊴ₗ g)) ≫ i' = (t ≫ i) ≫ X ◁ R.map g := by
    rw [Category.assoc, hi, ← Category.assoc]
  exact (congrArg (· ≫ i') hp').trans ht

private theorem tensorRightAdjunction_counit_app (X Y A : C) [ExactPairing X Y] :
    (tensorRightAdjunction X Y).counit.app A =
      (α_ A Y X).hom ≫ A ◁ ε_ X Y ≫ (ρ_ A).hom := by
  rw [← Adjunction.homEquiv_symm_id, tensorRightAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  change (tensorRightHomEquiv (A ⊗ Y) X Y A).symm (𝟙 _) = _
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, id_whiskerRight, Category.id_comp]

/-- Evaluating the source-action internal-Hom comparison is tensor evaluation against the
paired dual, followed by the original represented evaluation. -/
@[reassoc] theorem internalHomActionIsoOfExactPairing_hom_app_eval (X Y : C)
    [ExactPairing X Y] {S : M ⥤ C} (adj' : actionRight C (X ⊙ₗ m) ⊣ S) (p : M) :
    (internalHomActionIsoOfExactPairing adj X Y adj').hom.app p ⊵ₗ (X ⊙ₗ m) ≫
        (αₗ (R.obj p ⊗ Y) X m).inv ≫
        ((α_ (R.obj p) Y X).hom ≫ R.obj p ◁ ε_ X Y ≫ (ρ_ (R.obj p)).hom) ⊵ₗ m ≫
        internalHomEval adj p = internalHomEval adj' p := by
  let a := internalHomActionAdjunctionOfExactPairing adj X Y
  have h := Adjunction.rightAdjointUniq_hom_app_counit adj' a p
  have ha : a.counit.app p = (αₗ (R.obj p ⊗ Y) X m).inv ≫
      (tensorRightAdjunction X Y).counit.app (R.obj p) ⊵ₗ m ≫ internalHomEval adj p := by
    dsimp only [a, internalHomActionAdjunctionOfExactPairing, Adjunction.ofNatIsoLeft,
      NatTrans.comp_app, Functor.whiskerLeft_app]
    rw [Adjunction.comp_counit_app, ← internalHomEval_eq_counit_app]
    simp only [actionTensorRightIso, Functor.comp_obj]
    rfl
  rw [ha, tensorRightAdjunction_counit_app, ← internalHomEval_eq_counit_app] at h
  exact h

/-- The inverse source-action comparison evaluates by contracting the paired dual. -/
@[reassoc] theorem internalHomActionIsoOfExactPairing_inv_app_eval (X Y : C)
    [ExactPairing X Y] {S : M ⥤ C} (adj' : actionRight C (X ⊙ₗ m) ⊣ S) (p : M) :
    (internalHomActionIsoOfExactPairing adj X Y adj').inv.app p ⊵ₗ (X ⊙ₗ m) ≫
        internalHomEval adj' p = (αₗ (R.obj p ⊗ Y) X m).inv ≫
          (tensorRightAdjunction X Y).counit.app (R.obj p) ⊵ₗ m ≫ internalHomEval adj p := by
  let i : S.obj p ≅ R.obj p ⊗ Y := (internalHomActionIsoOfExactPairing adj X Y adj').app p
  let c : (R.obj p ⊗ Y) ⊗ X ⟶ R.obj p := (tensorRightAdjunction X Y).counit.app (R.obj p)
  have hc : c = (α_ (R.obj p) Y X).hom ≫ R.obj p ◁ ε_ X Y ≫ (ρ_ (R.obj p)).hom :=
    tensorRightAdjunction_counit_app X Y (R.obj p)
  have h : i.hom ⊵ₗ (X ⊙ₗ m) ≫ (αₗ (R.obj p ⊗ Y) X m).inv ≫
      c ⊵ₗ m ≫ internalHomEval adj p = internalHomEval adj' p := by
    rw [hc]
    exact internalHomActionIsoOfExactPairing_hom_app_eval adj X Y adj' p
  change i.inv ⊵ₗ (X ⊙ₗ m) ≫ internalHomEval adj' p = _
  rw [← h]
  simp only [← Category.assoc, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft,
    Category.id_comp]
  rfl

/-- Tensoring the middle object in internal-Hom composition contracts the paired dual
between the two factors. This is the source/target tensor compatibility of EGNO7.9.9. -/
@[reassoc] theorem internalHomComp_tensor_middle (X Y : C) [ExactPairing X Y]
    {n : M} {S T : M ⥤ C} (adjS : actionRight C n ⊣ S)
    (adjT : actionRight C (X ⊙ₗ n) ⊣ T) (p : M) :
    ((internalHomActionIsoOfExactPairing adjS X Y adjT).inv.app p ⊗ₘ
        internalHomTensorStrength adj X n) ≫ internalHomComp adj adjT p =
      (α_ (S.obj p ⊗ Y) X (R.obj n)).inv ≫
        (tensorRightAdjunction X Y).counit.app (S.obj p) ▷ R.obj n ≫
          internalHomComp adj adjS p := by
  let e : T.obj p ≅ S.obj p ⊗ Y :=
    (internalHomActionIsoOfExactPairing adjS X Y adjT).app p
  let c : (S.obj p ⊗ Y) ⊗ X ⟶ S.obj p :=
    (tensorRightAdjunction X Y).counit.app (S.obj p)
  have he : e.inv ⊵ₗ (X ⊙ₗ n) ≫ internalHomEval adjT p =
      (αₗ (S.obj p ⊗ Y) X n).inv ≫ c ⊵ₗ n ≫ internalHomEval adjS p :=
    internalHomActionIsoOfExactPairing_inv_app_eval adjS X Y adjT p
  apply (adj.homEquiv _ p).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change ((e.inv ⊗ₘ internalHomTensorStrength adj X n) ≫ internalHomComp adj adjT p) ⊵ₗ m ≫
    internalHomEval adj p = ((α_ (S.obj p ⊗ Y) X (R.obj n)).inv ≫
      c ▷ R.obj n ≫ internalHomComp adj adjS p) ⊵ₗ m ≫ internalHomEval adj p
  simp only [tensorHom_def', comp_actionHomLeft, Category.assoc,
    whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc,
    internalHomComp_eval]
  rw [← action_exchange_assoc, ← actionHomRight_comp_assoc, internalHomTensorStrength_eval]
  simp only [actionHomRight_comp, Category.assoc]
  rw [he]
  have h := actionAssocIso_inv_naturality (𝟙 (S.obj p ⊗ Y)) (𝟙 X) (internalHomEval adj n)
  simp only [id_actionHom, id_tensorHom_id] at h
  rw [reassoc_of% h, action_exchange_assoc]
  have a := congrArg (fun f => (α_ (S.obj p ⊗ Y) X (R.obj n)).inv ⊵ₗ m ≫ f ≫
    (αₗ (S.obj p ⊗ Y) X (R.obj n ⊙ₗ m)).inv)
      (associator_actionHom (S.obj p ⊗ Y) X (R.obj n) m)
  simp only [Category.assoc, inv_hom_actionHomLeft_assoc, Iso.hom_inv_id,
    Category.comp_id] at a
  rw [reassoc_of% a]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
