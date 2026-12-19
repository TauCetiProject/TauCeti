/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomRightAction

/-!
# Composition of represented internal-Hom objects

Supplied right adjoints of fixed-object action functors represent internal-Hom objects.
Composition is the transpose of successive evaluations. It has both unit laws and is
associative. The internal endomorphism multiplication and its right actions are its
specializations. No braiding, rigidity or semisimplicity is required.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m n p : M} {R S T : M ⥤ C}
  (adjR : actionRight C m ⊣ R) (adjS : actionRight C n ⊣ S)
  (adjT : actionRight C p ⊣ T)

/-- Evaluation at the fixed object is evaluation of its internal endomorphism algebra. -/
@[simp] theorem internalHomEval_self :
    internalHomEval adjR m = internalEndEval adjR := by
  rw [internalHomEval_eq_counit_app, internalEndEval_eq_counit_app]

/-- Composition of represented internal-Hom objects is transposed successive evaluation. -/
noncomputable def internalHomComp (p : M) : S.obj p ⊗ R.obj n ⟶ R.obj p :=
  adjR.homEquiv _ _ ((αₗ (S.obj p) (R.obj n) m).hom ≫
    S.obj p ⊴ₗ internalHomEval adjR n ≫ internalHomEval adjS p)

/-- Evaluating internal-Hom composition gives two successive evaluations. -/
@[simp] theorem internalHomComp_eval (p : M) :
    internalHomComp adjR adjS p ⊵ₗ m ≫ internalHomEval adjR p =
      (αₗ (S.obj p) (R.obj n) m).hom ≫
        S.obj p ⊴ₗ internalHomEval adjR n ≫ internalHomEval adjS p := by
  rw [internalHomEval_eq_counit_app]
  exact (adjR.homEquiv _ _).symm_apply_apply _

/-- The identity internal endomorphism at the target is a left unit for composition. -/
@[reassoc] theorem internalHomComp_one_left :
    internalEndOne adjS ▷ R.obj n ≫ internalHomComp adjR adjS n = (λ_ (R.obj n)).hom := by
  apply (adjR.homEquiv _ n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalEndOne adjS ▷ R.obj n ≫ internalHomComp adjR adjS n) ⊵ₗ m ≫
      internalHomEval adjR n = (λ_ (R.obj n)).hom ⊵ₗ m ≫ internalHomEval adjR n
  simp only [comp_actionHomLeft, Category.assoc, internalHomComp_eval,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalHomEval_self, internalEndOne_eval, leftUnitor_actionHom]
  rw [Category.assoc, actionUnitIso_hom_naturality]

/-- The identity internal endomorphism at the source is a right unit for composition. -/
@[reassoc] theorem internalHomComp_one_right (n : M) :
    R.obj n ◁ internalEndOne adjR ≫ internalHomComp adjR adjR n = (ρ_ (R.obj n)).hom := by
  apply (adjR.homEquiv _ n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (R.obj n ◁ internalEndOne adjR ≫ internalHomComp adjR adjR n) ⊵ₗ m ≫
      internalHomEval adjR n = (ρ_ (R.obj n)).hom ⊵ₗ m ≫ internalHomEval adjR n
  simp only [comp_actionHomLeft, Category.assoc, internalHomComp_eval,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, internalHomEval_self,
    internalEndOne_eval, rightUnitor_actionHom]
  simp only [Category.assoc]

/-- Composition of represented internal-Hom objects is associative. -/
@[reassoc] theorem internalHomComp_assoc (q : M) :
    internalHomComp adjS adjT q ▷ R.obj n ≫ internalHomComp adjR adjS q =
      (α_ (T.obj q) (S.obj p) (R.obj n)).hom ≫
        T.obj q ◁ internalHomComp adjR adjS p ≫ internalHomComp adjR adjT q := by
  apply (adjR.homEquiv _ q).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomComp adjS adjT q ▷ R.obj n ≫ internalHomComp adjR adjS q) ⊵ₗ m ≫
      internalHomEval adjR q =
    ((α_ (T.obj q) (S.obj p) (R.obj n)).hom ≫
      T.obj q ◁ internalHomComp adjR adjS p ≫ internalHomComp adjR adjT q) ⊵ₗ m ≫
        internalHomEval adjR q
  simp only [comp_actionHomLeft, Category.assoc, internalHomComp_eval,
    whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalHomComp_eval,
    ← actionHomRight_comp_assoc, internalHomComp_eval]
  simp only [actionHomRight_comp, Category.assoc]
  rw [associator_actionHom_assoc]
  have h := actionAssocIso_hom_naturality
    (𝟙 (T.obj q)) (𝟙 (S.obj p)) (internalHomEval adjR n)
  simp only [id_tensorHom_id, id_actionHom] at h
  rw [reassoc_of% h]

/-- Internal-Hom composition is natural in the final target. -/
@[reassoc] theorem internalHomComp_naturality {p q : M} (f : p ⟶ q) :
    internalHomComp adjR adjS p ≫ R.map f =
      (S.map f ⊗ₘ 𝟙 (R.obj n)) ≫ internalHomComp adjR adjS q := by
  apply (adjR.homEquiv _ q).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomComp adjR adjS p ≫ R.map f) ⊵ₗ m ≫ internalHomEval adjR q =
    ((S.map f ⊗ₘ 𝟙 (R.obj n)) ≫ internalHomComp adjR adjS q) ⊵ₗ m ≫
      internalHomEval adjR q
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    internalHomComp_eval, tensorHom_def, whiskerLeft_id, Category.comp_id,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalHomEval_naturality]
  simpa only [Category.assoc] using
    congrArg (fun g => g ≫ f) (internalHomComp_eval adjR adjS p)

/-- Composition with internal endomorphisms is the represented internal-Hom right action. -/
@[simp] theorem internalHomComp_self_left (n : M) :
    internalHomComp adjR adjR n = internalHomRightAction adjR n := by
  apply (adjR.homEquiv _ n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change internalHomComp adjR adjR n ⊵ₗ m ≫ internalHomEval adjR n =
    internalHomRightAction adjR n ⊵ₗ m ≫ internalHomEval adjR n
  rw [internalHomComp_eval, internalHomRightAction_eval, internalHomEval_self]

/-- Endomorphism composition is multiplication in the internal endomorphism algebra. -/
theorem internalHomComp_self :
    internalHomComp adjR adjR m = internalEndMul adjR := by
  apply (adjR.homEquiv _ m).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change internalHomComp adjR adjR m ⊵ₗ m ≫ internalHomEval adjR m =
    internalEndMul adjR ⊵ₗ m ≫ internalHomEval adjR m
  rw [internalHomComp_eval, internalHomEval_self, internalEndMul_eval]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
