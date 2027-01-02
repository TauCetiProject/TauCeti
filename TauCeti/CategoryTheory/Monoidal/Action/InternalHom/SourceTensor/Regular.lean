/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.SourceTensor.Basic

/- AI assistance: aided by Muse Spark and Codex; Claude also assisted. -/

/-!
# The source-tensor comparison for the regular left action

The component at the tensor unit uses the adjunctions `ExactPairing.actionAdjunction` of the chosen
right duals.
It specializes Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Lemma 7.9.4, equation (7.26),
to the regular action, for the internal-end calculation in the center dominance argument.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The component `[X ▷ 𝟙, 𝟙] ≅ [𝟙, 𝟙] ⊗ Xᘁ` for the regular action with the adjunctions of the
chosen right duals as the representatives. -/
noncomputable def regularInternalHomSourceTensorUnitIso (X : C) :
    ((𝟙_ C) ⊗ (X ⊗ 𝟙_ C)ᘁ) ≅
      (((𝟙_ C) ⊗ (RightRigidCategory.rightDual (𝟙_ C)).rightDual) ⊗ Xᘁ) :=
  (internalHomSourceTensorIso
    (m := 𝟙_ C) (B := X)
    (RightRigidCategory.rightDual (𝟙_ C)).exact.actionAdjunction
    (RightRigidCategory.rightDual (X ⊗ 𝟙_ C)).exact.actionAdjunction (B' := Xᘁ)).app (𝟙_ C)

-- Check contravariance for precomposition by the evaluation of the pairing of Y and Yᘁ.
example (B Y n : C) :
    (internalHomMap (RightRigidCategory.rightDual (𝟙_ C)).exact.actionAdjunction
      (RightRigidCategory.rightDual (Yᘁ ⊗ Y)).exact.actionAdjunction
      (G := 𝟭 C) (ε_ Y Yᘁ)).app n ▷ Bᘁ =
    (internalHomSourceTensorIso (RightRigidCategory.rightDual (𝟙_ C)).exact.actionAdjunction
      (RightRigidCategory.rightDual (B ⊗ 𝟙_ C)).exact.actionAdjunction (B' := Bᘁ)).inv.app n ≫
      (internalHomMap (RightRigidCategory.rightDual (B ⊗ 𝟙_ C)).exact.actionAdjunction
        (RightRigidCategory.rightDual (B ⊗ (Yᘁ ⊗ Y))).exact.actionAdjunction
        (G := 𝟭 C) (B ⊴ₗ ε_ Y Yᘁ)).app n ≫
      (internalHomSourceTensorIso (RightRigidCategory.rightDual (Yᘁ ⊗ Y)).exact.actionAdjunction
        (RightRigidCategory.rightDual (B ⊗ (Yᘁ ⊗ Y))).exact.actionAdjunction
        (B' := Bᘁ)).hom.app n := by
  rw [internalHomSourceTensorIso_hom_source
    (RightRigidCategory.rightDual (𝟙_ C)).exact.actionAdjunction
    (RightRigidCategory.rightDual (B ⊗ 𝟙_ C)).exact.actionAdjunction
    (RightRigidCategory.rightDual (Yᘁ ⊗ Y)).exact.actionAdjunction
    (RightRigidCategory.rightDual (B ⊗ (Yᘁ ⊗ Y))).exact.actionAdjunction (ε_ Y Yᘁ) n,
    Iso.inv_hom_id_app_assoc]

-- Check that the regular action associator connects the two independent constructions.
example (B D m n : C) :
    (internalHomMap
      (internalHomSourceTensorAdjunction
        (internalHomSourceTensorAdjunction
          (RightRigidCategory.rightDual m).exact.actionAdjunction D Dᘁ) B Bᘁ)
      (internalHomSourceTensorAdjunction
        (RightRigidCategory.rightDual m).exact.actionAdjunction (B ⊗ D) (B ⊗ D)ᘁ)
      (G := 𝟭 C) (α_ B D m).hom).app n =
    (α_ (n ⊗ mᘁ) Dᘁ Bᘁ).hom ≫ (n ⊗ mᘁ) ◁ (rightDualTensorIso B D).inv :=
  internalHomMap_sourceTensor_tensor (RightRigidCategory.rightDual m).exact.actionAdjunction B D n

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
