/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomComposition

/-!
# The action tensor comparison for represented internal Homs

The right adjoint of a fixed-object action functor has a canonical tensor comparison
with the action. It transposes evaluation after the action associator. The comparison
is natural in both variables, respects the action unit and associator, and intertwines
the internal endomorphism right actions.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Lemma 7.9.4 and Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The canonical comparison between tensoring an internal Hom and acting on its target. -/
noncomputable def internalHomTensorStrength (X : C) (n : M) :
    X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n) :=
  adj.homEquiv _ _ ((αₗ X (R.obj n) m).hom ≫ X ⊴ₗ internalHomEval adj n)

/-- Evaluation of the tensor comparison is evaluation after the action associator. -/
@[simp] theorem internalHomTensorStrength_eval (X : C) (n : M) :
    internalHomTensorStrength adj X n ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ n) =
      (αₗ X (R.obj n) m).hom ≫ X ⊴ₗ internalHomEval adj n := by
  rw [internalHomEval_eq_counit_app]
  exact (adj.homEquiv _ _).symm_apply_apply _

/-- The tensor comparison is natural in the target of the internal Hom. -/
@[reassoc] theorem internalHomTensorStrength_naturality (X : C) {n n' : M} (f : n ⟶ n') :
    internalHomTensorStrength adj X n ≫ R.map (X ⊴ₗ f) =
      X ◁ R.map f ≫ internalHomTensorStrength adj X n' := by
  apply (adj.homEquiv _ (X ⊙ₗ n')).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomTensorStrength adj X n ≫ R.map (X ⊴ₗ f)) ⊵ₗ m ≫
      internalHomEval adj (X ⊙ₗ n') =
    (X ◁ R.map f ≫ internalHomTensorStrength adj X n') ⊵ₗ m ≫
      internalHomEval adj (X ⊙ₗ n')
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    internalHomTensorStrength_eval, whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, internalHomTensorStrength_eval]
  simp only [Category.assoc, ← actionHomRight_comp, internalHomEval_naturality]

/-- The tensor comparison is natural in the acting object. -/
@[reassoc] theorem internalHomTensorStrength_naturality_left {X Y : C} (f : X ⟶ Y) (n : M) :
    internalHomTensorStrength adj X n ≫ R.map (f ⊵ₗ n) =
      f ▷ R.obj n ≫ internalHomTensorStrength adj Y n := by
  apply (adj.homEquiv _ (Y ⊙ₗ n)).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomTensorStrength adj X n ≫ R.map (f ⊵ₗ n)) ⊵ₗ m ≫
      internalHomEval adj (Y ⊙ₗ n) =
    (f ▷ R.obj n ≫ internalHomTensorStrength adj Y n) ⊵ₗ m ≫
      internalHomEval adj (Y ⊙ₗ n)
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    internalHomTensorStrength_eval, whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, internalHomTensorStrength_eval]
  simp only [Category.assoc]
  rw [action_exchange]

/-- The tensor comparison respects the action unit. -/
@[reassoc] theorem internalHomTensorStrength_unit (n : M) :
    internalHomTensorStrength adj (𝟙_ C) n ≫ R.map (λₗ n).hom = (λ_ (R.obj n)).hom := by
  apply (adj.homEquiv _ n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomTensorStrength adj (𝟙_ C) n ≫ R.map (λₗ n).hom) ⊵ₗ m ≫
      internalHomEval adj n = (λ_ (R.obj n)).hom ⊵ₗ m ≫ internalHomEval adj n
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    leftUnitor_actionHom]
  rw [← Category.assoc, internalHomTensorStrength_eval]
  simp only [Category.assoc]
  rw [← actionUnitIso_hom_naturality]

/-- The tensor comparison respects the action associator. -/
@[reassoc] theorem internalHomTensorStrength_tensor (X Y : C) (n : M) :
    internalHomTensorStrength adj (X ⊗ Y) n ≫ R.map (αₗ X Y n).hom =
      (α_ X Y (R.obj n)).hom ≫ X ◁ internalHomTensorStrength adj Y n ≫
        internalHomTensorStrength adj X (Y ⊙ₗ n) := by
  apply (adj.homEquiv _ (X ⊙ₗ Y ⊙ₗ n)).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomTensorStrength adj (X ⊗ Y) n ≫ R.map (αₗ X Y n).hom) ⊵ₗ m ≫
      internalHomEval adj (X ⊙ₗ Y ⊙ₗ n) =
    ((α_ X Y (R.obj n)).hom ≫ X ◁ internalHomTensorStrength adj Y n ≫
      internalHomTensorStrength adj X (Y ⊙ₗ n)) ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ Y ⊙ₗ n)
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    internalHomTensorStrength_eval, whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, internalHomTensorStrength_eval]
  simp only [Category.assoc]
  rw [← actionHomRight_comp, internalHomTensorStrength_eval]
  simp only [actionHomRight_comp]
  rw [associator_actionHom_assoc]
  have h := actionAssocIso_hom_naturality (𝟙 X) (𝟙 Y) (internalHomEval adj n)
  simp only [id_tensorHom_id, id_actionHom] at h
  rw [h]

/-- The tensor comparison intertwines composition of arbitrary represented internal Homs. -/
@[reassoc] theorem internalHomTensorStrength_comp {n : M} {S : M ⥤ C}
    (adjS : actionRight C n ⊣ S) (X : C) (p : M) :
    (α_ X (S.obj p) (R.obj n)).hom ≫ X ◁ internalHomComp adj adjS p ≫
        internalHomTensorStrength adj X p =
      internalHomTensorStrength adjS X p ▷ R.obj n ≫
        internalHomComp adj adjS (X ⊙ₗ p) := by
  apply (adj.homEquiv _ (X ⊙ₗ p)).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change ((α_ X (S.obj p) (R.obj n)).hom ≫ X ◁ internalHomComp adj adjS p ≫
      internalHomTensorStrength adj X p) ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ p) =
    (internalHomTensorStrength adjS X p ▷ R.obj n ≫
      internalHomComp adj adjS (X ⊙ₗ p)) ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ p)
  simp only [comp_actionHomLeft, Category.assoc, internalHomTensorStrength_eval,
    internalHomComp_eval, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, internalHomComp_eval,
    ← action_exchange_assoc, internalHomTensorStrength_eval]
  simp only [actionHomRight_comp]
  rw [associator_actionHom_assoc]
  have h := actionAssocIso_hom_naturality (𝟙 X) (𝟙 (S.obj p)) (internalHomEval adj n)
  simp only [id_tensorHom_id, id_actionHom] at h
  rw [reassoc_of% h]

/-- The tensor comparison intertwines the internal endomorphism right actions. -/
@[reassoc] theorem internalHomTensorStrength_rightAction (X : C) (n : M) :
    (α_ X (R.obj n) (R.obj m)).hom ≫ X ◁ internalHomRightAction adj n ≫
        internalHomTensorStrength adj X n =
      internalHomTensorStrength adj X n ▷ R.obj m ≫
        internalHomRightAction adj (X ⊙ₗ n) := by
  simpa only [internalHomComp_self_left] using internalHomTensorStrength_comp adj adj X n

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
