/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.CarrierDual.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Relative tensors of dual carriers

The right dual of a left internal module is an actual input to relative tensoring with an
arbitrary bimodule. For a regular bimodule, evaluation of the representative map is
computed by the original left-module action. When both the left module and the bimodule
are regular, this action is the original multiplication.

## References

* C. Douglas, C. Schommer-Pries and N. Snyder, *The balanced tensor product of module
  categories*, Remark 3.5.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite Limits MonObj

universe v u

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  {A B : Mon C}

/-- Relative tensoring with a bimodule after taking right duals of left-module carriers. -/
noncomputable def carrierDualTensor [RightRigidCategory C] (X : Bimod A B) :
    (Mod C A.X)ᵒᵖ ⥤ Mod Cᴹᵒᵖ (mop B.X) :=
  Mod.carrierRightDual ⋙ rightModTensor X

/-- The defining equation exposes relative tensoring to its quotient API. -/
theorem carrierDualTensor_def [RightRigidCategory C] (X : Bimod A B) :
    carrierDualTensor X = Mod.carrierRightDual ⋙ rightModTensor X := (rfl)

end Bimod

namespace CategoryTheory.Mon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Evaluation after the regular-bimodule comparison computes the original module action.
Only the module carrier needs a right dual; the monoid need not be dualizable. -/
@[reassoc]
theorem rightDual_rightModTensorπ_evaluation (A : Mon C) (M : Mod C A.X)
    [HasRightDual M.X] :
    (Bimod.rightModTensorπ (Bimod.regular A) (Mod.rightDual M) ≫
        ((Bimod.rightModTensorRegularIso A).hom.app (Mod.rightDual M)).hom.unmop) ▷
          M.X ≫ ε_ M.X M.Xᘁ =
      (α_ M.Xᘁ A.X M.X).hom ≫ M.Xᘁ ◁ M.mod.smul ≫ ε_ M.X M.Xᘁ := by
  exact (congrArg (fun f => f ▷ M.X ≫ ε_ M.X M.Xᘁ)
    (Bimod.rightModTensorπ_rightModTensorRegularIso_hom_app_hom
      (Mod.rightDual M))).trans (Mod.rightDualSmul_evaluation M)

/-- When both inputs are regular, evaluation of the quotient representative is multiplication. -/
@[reassoc]
theorem rightDual_regular_rightModTensorπ_evaluation (A : Mon C) [HasRightDual A.X] :
    let : HasRightDual (Mod.regular A.X).X := inferInstanceAs (HasRightDual A.X)
    (Bimod.rightModTensorπ (Bimod.regular A) (Mod.rightDual (Mod.regular A.X)) ≫
        ((Bimod.rightModTensorRegularIso A).hom.app
          (Mod.rightDual (Mod.regular A.X))).hom.unmop) ▷ A.X ≫ ε_ A.X A.Xᘁ =
      (α_ A.Xᘁ A.X A.X).hom ≫ A.Xᘁ ◁ μ[A.X] ≫ ε_ A.X A.Xᘁ := by
  let : HasRightDual (Mod.regular A.X).X := inferInstanceAs (HasRightDual A.X)
  exact rightDual_rightModTensorπ_evaluation A (Mod.regular A.X)

end CategoryTheory.Mon
