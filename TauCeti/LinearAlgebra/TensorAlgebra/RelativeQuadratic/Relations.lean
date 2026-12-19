/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic

/-!
# Left and right modules of quadratic relations

The relation space is a submodule over the enveloping algebra. Restrict its scalars
to either copy of the base ring to form one-sided quotients of the balanced tensor square.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 05 (`05-mixed-double-orthogonality.patch`,
Git tree `7ccad13929f67629b4b46b1d4aab9584addd5a91`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

local notation "T" => BalancedTensorProduct k S V V
local notation "E" => S ⊗[k] Sᵐᵒᵖ

/-- The relation space with scalars restricted to the left copy of the base ring. -/
def leftRelations : Submodule S T := by
  letI : SMul S E :=
    (Algebra.TensorProduct.moduleLeft (k := k) (A := S) (B := Sᵐᵒᵖ) E).toDistribMulAction.toSMul
  letI : IsScalarTower S E T := ⟨fun s a x ↦ by
    rw [Algebra.TensorProduct.smul_moduleLeft (k := k) (B := Sᵐᵒᵖ) E s a,
      smul_eq_mul, mul_smul, TensorProduct.Algebra.smul_def, one_smul]⟩
  exact R.restrictScalars S

/-- Restricting to the left scalar action preserves the elements of the relations. -/
@[simp]
theorem mem_leftRelations_iff (x : T) : x ∈ leftRelations R ↔ x ∈ R := Iff.rfl

/-- The relation space with scalars restricted to the right copy of the base ring. -/
def rightRelations : Submodule Sᵐᵒᵖ T := by
  letI : SMul Sᵐᵒᵖ E :=
    (Algebra.TensorProduct.moduleRight (k := k) (A := S) (B := Sᵐᵒᵖ) E).toDistribMulAction.toSMul
  letI : IsScalarTower Sᵐᵒᵖ E T := ⟨fun b a x ↦ by
    rw [Algebra.TensorProduct.smul_moduleRight (k := k) (A := S) E b a,
      smul_eq_mul, mul_smul, TensorProduct.Algebra.smul_def, one_smul]⟩
  exact R.restrictScalars Sᵐᵒᵖ

/-- Restricting to the right scalar action preserves the elements of the relations. -/
@[simp]
theorem mem_rightRelations_iff (x : T) : x ∈ rightRelations R ↔ x ∈ R := Iff.rfl

end TauCeti.RelativeQuadraticAlgebra
