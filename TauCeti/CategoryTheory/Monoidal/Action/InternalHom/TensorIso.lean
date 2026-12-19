/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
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
    -- Expand the two composed functor maps to action-associator naturality.
    change (Y ◁ f) ⊵ₗ m ≫ (αₗ Y T' m).hom =
      (αₗ Y T m).hom ≫ Y ⊴ₗ f ⊵ₗ m
    simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The represented tensor adjunction obtained from an exact pairing. -/
noncomputable def internalHomTensorAdjunctionOfExactPairing (X Y : C) [ExactPairing X Y] :
    actionRight C m ⋙ actionLeft M Y ⊣ R ⋙ tensorLeft X :=
  ((tensorLeftAdjunction X Y).comp adj).ofNatIsoLeft (actionTensorLeftIso m Y)

/-- The composed tensor/action counit is tensor evaluation followed by represented evaluation. -/
lemma internalHomTensorAdjunctionOfExactPairing_counit_app (X Y : C)
    [ExactPairing X Y] (n : M) :
    (internalHomTensorAdjunctionOfExactPairing adj X Y).counit.app n =
      (αₗ Y (X ⊗ R.obj n) m).inv ≫
        (tensorLeftAdjunction X Y).counit.app (R.obj n) ⊵ₗ m ≫ internalHomEval adj n := by
  -- ofNatIsoLeft transports the left functor across the action associator.
  dsimp only [internalHomTensorAdjunctionOfExactPairing, Adjunction.ofNatIsoLeft,
    NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [Adjunction.comp_counit_app, ← internalHomEval_eq_counit_app]
  simp only [actionTensorLeftIso, Functor.comp_obj]
  rfl

/-- An exact pairing supplies a natural tensor isomorphism for represented internal Homs. -/
noncomputable def internalHomTensorIsoOfExactPairing (X Y : C) [ExactPairing X Y] :
    R ⋙ tensorLeft X ≅ actionLeft M X ⋙ R :=
  (internalHomTensorAdjunctionOfExactPairing adj X Y).rightAdjointUniq
    (adj.comp (actionLeftAdjunction X Y))

/-- A right dual supplies the natural tensor isomorphism for a represented internal Hom. -/
noncomputable def internalHomTensorIso (X : C) [HasRightDual X] :
    R ⋙ tensorLeft X ≅ actionLeft M X ⋙ R :=
  internalHomTensorIsoOfExactPairing adj X Xᘁ

/-- The natural tensor isomorphism is the canonical comparison obtained by transposing
acted-on evaluation. In particular that comparison is invertible under an exact pairing. -/
@[simp] theorem internalHomTensorIsoOfExactPairing_hom_app (X Y : C) [ExactPairing X Y] (n : M) :
    (internalHomTensorIsoOfExactPairing adj X Y).hom.app n =
      internalHomTensorStrength adj X n := by
  let a := internalHomTensorAdjunctionOfExactPairing adj X Y
  let b := adj.comp (actionLeftAdjunction (M := M) X Y)
  -- Expand the tensor isomorphism to the right-adjoint uniqueness comparison.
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
  -- Evaluate the first adjunction at the identity and expand the second composed Hom map.
  change a.counit.app n = (e.trans d).symm (internalHomTensorStrength adj X n)
  rw [Equiv.symm_trans_apply, hd, he]
  rw [internalHomTensorStrength_eval, actionHomRight_comp, Category.assoc,
    actionPairingCounit_naturality, ← Category.assoc, actionPairingCounit_tensor]
  rw [internalHomTensorAdjunctionOfExactPairing_counit_app]
  rw [TauCeti.tensorLeftAdjunction_counit_app]
  exact (Category.assoc _ _ _).symm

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
@[simp] theorem internalHomTensorIso_hom_app (X : C) [HasRightDual X] (n : M) :
    (internalHomTensorIso adj X).hom.app n = internalHomTensorStrength adj X n := by
  exact internalHomTensorIsoOfExactPairing_hom_app adj X Xᘁ n

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
