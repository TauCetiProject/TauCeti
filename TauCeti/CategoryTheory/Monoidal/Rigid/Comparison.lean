/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/-!
# Comparing choices of right duals

Two choices of right duals on the same monoidal category determine canonically isomorphic
monoidal functors. The components are Mathlib's `rightDualIso` comparisons, characterized by
compatibility with the evaluations, or equivalently with the coevaluations. This singles out
one comparison even when the functors have nontrivial monoidal automorphisms.

The target of `rightDualFunctor` reverses both arrows and tensor products. Thus the forward
comparison from the functor of `R` to that of `S` has underlying arrows from the duals of
`S` to those of `R`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite ExactPairing TauCeti

universe v u

namespace CategoryTheory.RightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (R S : RightRigidCategory C)

/-- The natural comparison between the right dual functors of two choices of right duals. -/
noncomputable def rightDualFunctorIso :
    @rightDualFunctor C _ _ R ≅ @rightDualFunctor C _ _ S :=
  NatIso.ofComponents (fun X ↦ (mopFunctor Cᵒᵖ).mapIso
    (rightDualIso (S.rightDual X).exact (R.rightDual X).exact).op) fun {X Y} f ↦ by
      apply Quiver.Hom.unmop_inj
      apply Quiver.Hom.unop_inj
      -- The underlying maps are mates, with composition reversed by the opposite category.
      simp only [rightDualFunctor_map, TauCeti.rightAdjointMate_eq_rightMate]
      exact rightDualIso_hom_comp_rightMate (S.rightDual X).exact (R.rightDual X).exact
        (S.rightDual Y).exact (R.rightDual Y).exact f

/-- The forward comparison uses the canonical maps from the duals of `S` to those of `R`. -/
@[simp] theorem rightDualFunctorIso_hom_app (X : C) :
    (R.rightDualFunctorIso S).hom.app X =
      (rightDualIso (S.rightDual X).exact (R.rightDual X).exact).hom.op.mop := (rfl)

/-- The inverse comparison is given by the inverse maps of the same comparisons. -/
@[simp] theorem rightDualFunctorIso_inv_app (X : C) :
    (R.rightDualFunctorIso S).inv.app X =
      (rightDualIso (S.rightDual X).exact (R.rightDual X).exact).inv.op.mop := (rfl)

/-- Comparing a choice of duals to itself gives the identity. -/
@[simp] theorem rightDualFunctorIso_self :
    R.rightDualFunctorIso R = Iso.refl (@rightDualFunctor C _ _ R) := by
  ext X
  apply Quiver.Hom.unmop_inj
  apply Quiver.Hom.unop_inj
  rw [rightDualFunctorIso_hom_app, rightDualIso_id]
  -- Both sides are identities after removing the two opposite-category wrappers.
  rfl

/-- Inverting the comparison exchanges the two choices of right duals. -/
@[simp] theorem rightDualFunctorIso_symm :
    (R.rightDualFunctorIso S).symm = S.rightDualFunctorIso R := by
  ext X
  rw [Iso.symm_hom, rightDualFunctorIso_inv_app, rightDualFunctorIso_hom_app,
    rightDualIso_inv, rightDualIso_hom]

/-- Comparing through an intermediate choice of duals gives the direct comparison. -/
@[simp] theorem rightDualFunctorIso_trans (T : RightRigidCategory C) :
    R.rightDualFunctorIso S ≪≫ S.rightDualFunctorIso T = R.rightDualFunctorIso T := by
  ext X
  simp only [Iso.trans_hom, NatTrans.comp_app, rightDualFunctorIso_hom_app]
  apply Quiver.Hom.unmop_inj
  apply Quiver.Hom.unop_inj
  exact congrArg Iso.hom (rightDualIso_trans (T.rightDual X).exact (S.rightDual X).exact
    (R.rightDual X).exact)

/-- The comparison is monoidal for the canonical strong monoidal structures. -/
instance rightDualFunctorIso_isMonoidal : NatTrans.IsMonoidal (R.rightDualFunctorIso S).hom where
  unit := by
    rw [rightDualFunctor_ε, rightDualFunctor_ε, rightDualFunctorIso_hom_app]
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    exact congrArg Iso.hom (rightDualIso_trans (S.rightDual (𝟙_ C)).exact
      (R.rightDual (𝟙_ C)).exact exactPairingUnit)
  tensor X Y := by
    simp only [rightDualFunctor_μ, rightDualFunctorIso_hom_app]
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    -- Compare both routes to the reversed tensor product of the R-duals.
    let p := @ExactPairing.tensor C _ _ X Y _ _ (R.rightDual X).exact (R.rightDual Y).exact
    let q := @ExactPairing.tensor C _ _ X Y _ _ (S.rightDual X).exact (S.rightDual Y).exact
    have h := (rightDualIso_trans (S.rightDual (X ⊗ Y)).exact (R.rightDual (X ⊗ Y)).exact p).trans
      (rightDualIso_trans _ q p).symm
    rw [rightDualIso_tensor] at h
    exact congrArg Iso.hom h

/-- A natural transformation of right dual functors is the canonical comparison exactly when
it intertwines the evaluations. In particular, this compatibility forces invertibility. -/
theorem eq_rightDualFunctorIso_hom_iff_evaluation
    (α : @rightDualFunctor C _ _ R ⟶ @rightDualFunctor C _ _ S) :
    α = (R.rightDualFunctorIso S).hom ↔ ∀ X : C,
      (α.app X).unmop.unop ▷ X ≫ (R.rightDual X).exact.evaluation =
        (S.rightDual X).exact.evaluation := by
  have h (X : C) : ((R.rightDualFunctorIso S).hom.app X).unmop.unop ▷ X ≫
      (R.rightDual X).exact.evaluation = (S.rightDual X).exact.evaluation := by
    rw [rightDualFunctorIso_hom_app]
    exact rightDualIso_hom_whiskerRight_evaluation _ _
  refine ⟨fun e ↦ e.symm ▸ h, fun he ↦ ?_⟩
  ext X
  apply Quiver.Hom.unmop_inj
  apply Quiver.Hom.unop_inj
  exact @rightHom_ext C _ _ X _ _ (R.rightDual X).exact _ _ ((he X).trans (h X).symm)

/-- Compatibility with coevaluations alone also characterizes the canonical comparison. -/
theorem eq_rightDualFunctorIso_hom_iff_coevaluation
    (α : @rightDualFunctor C _ _ R ⟶ @rightDualFunctor C _ _ S) :
    α = (R.rightDualFunctorIso S).hom ↔ ∀ X : C,
      (S.rightDual X).exact.coevaluation ≫ X ◁ (α.app X).unmop.unop =
        (R.rightDual X).exact.coevaluation := by
  have h (X : C) : (S.rightDual X).exact.coevaluation ≫
      X ◁ ((R.rightDualFunctorIso S).hom.app X).unmop.unop =
        (R.rightDual X).exact.coevaluation := by
    rw [rightDualFunctorIso_hom_app]
    exact coevaluation_comp_whiskerLeft_rightDualIso_hom _ _
  refine ⟨fun e ↦ e.symm ▸ h, fun he ↦ ?_⟩
  ext X
  apply Quiver.Hom.unmop_inj
  apply Quiver.Hom.unop_inj
  exact @rightDualHom_ext C _ _ X _ _ (S.rightDual X).exact _ _ ((he X).trans (h X).symm)

end CategoryTheory.RightRigidCategory
