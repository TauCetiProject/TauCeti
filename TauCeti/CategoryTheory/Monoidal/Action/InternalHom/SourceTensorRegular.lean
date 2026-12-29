/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.SourceTensor

/- AI assistance: aided by Muse Spark and Codex. -/

/-!
# The source-tensor comparison for the regular left action

The component at the tensor unit uses the tensor adjunctions of the regular action.
It specializes Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Lemma 7.9.4, equation (7.26),
to the regular action, for the internal-end calculation in the center dominance argument.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The component `[X ▷ 𝟙, 𝟙] ≅ [𝟙, 𝟙] ⊗ Xᘁ` for the regular action with the right tensor
adjunctions as the chosen representatives. -/
noncomputable def regularInternalHomSourceTensorUnitIso (X : C) :
    ((𝟙_ C) ⊗ (X ⊗ 𝟙_ C)ᘁ) ≅
      (((𝟙_ C) ⊗ (RightRigidCategory.rightDual (𝟙_ C)).rightDual) ⊗ Xᘁ) :=
  (internalHomSourceTensorIso
    (m := 𝟙_ C) (B := X)
    (tensorRightAdjunction (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual)
    (tensorRightAdjunction (X ⊗ 𝟙_ C) (X ⊗ 𝟙_ C)ᘁ) (B' := Xᘁ)).app (𝟙_ C)

private noncomputable def regularAdjunction (m : C) :
    actionRight C m ⊣ tensorRight mᘁ :=
  tensorRightAdjunction m mᘁ

-- Check contravariance for precomposition by the evaluation of the pairing of Y and Yᘁ.
example (B Y n : C) :
    (internalHomMap (regularAdjunction (𝟙_ C)) (regularAdjunction (Yᘁ ⊗ Y))
      (G := 𝟭 C) (ε_ Y Yᘁ)).app n ▷ Bᘁ =
    (internalHomSourceTensorIso (regularAdjunction (𝟙_ C))
      (regularAdjunction (B ⊗ 𝟙_ C)) (B' := Bᘁ)).inv.app n ≫
      (internalHomMap (regularAdjunction (B ⊗ 𝟙_ C)) (regularAdjunction (B ⊗ (Yᘁ ⊗ Y)))
        (G := 𝟭 C) (B ⊴ₗ ε_ Y Yᘁ)).app n ≫
      (internalHomSourceTensorIso (regularAdjunction (Yᘁ ⊗ Y))
        (regularAdjunction (B ⊗ (Yᘁ ⊗ Y))) (B' := Bᘁ)).hom.app n := by
  rw [internalHomSourceTensorIso_hom_source (regularAdjunction (𝟙_ C))
    (regularAdjunction (B ⊗ 𝟙_ C)) (regularAdjunction (Yᘁ ⊗ Y))
    (regularAdjunction (B ⊗ (Yᘁ ⊗ Y))) (ε_ Y Yᘁ) n, Iso.inv_hom_id_app_assoc]

-- Check that the regular action associator connects the two independent constructions.
example (B D m n : C) :
    (internalHomMap
      (internalHomSourceTensorAdjunction
        (internalHomSourceTensorAdjunction (regularAdjunction m) D Dᘁ) B Bᘁ)
      (internalHomSourceTensorAdjunction (regularAdjunction m) (B ⊗ D) (B ⊗ D)ᘁ)
      (G := 𝟭 C) (α_ B D m).hom).app n =
    (α_ (n ⊗ mᘁ) Dᘁ Bᘁ).hom ≫ (n ⊗ mᘁ) ◁ (rightDualTensorIso B D).inv :=
  internalHomMap_sourceTensor_tensor (regularAdjunction m) B D n

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
