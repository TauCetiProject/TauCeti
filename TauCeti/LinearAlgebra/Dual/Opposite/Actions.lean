/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Opposite

/-!
# Precomposition on the dual of a bimodule

The dual of a right `D`-module inherits a right action by precomposition from
a commuting left action. In the opposite direction, the right action on an
`(D,E)`-bimodule `V` makes `Hom_D(V,X)` a left `E`-module. Both actions are explicit
so they can be used locally even when the codomain has its own action.
-/

public section

namespace TauCeti.OppositeDual

open MulOpposite

section RightDual

variable (E D M : Type*) [Semiring E] [Semiring D] [AddCommMonoid M]
  [Module E M] [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M]

local notation "F" => (M →ₗ[Dᵐᵒᵖ] D)

/-- The right `E`-action on the `D`-valued right dual of an `(E,D)`-bimodule. -/
@[instance_reducible]
def rightDualModule : Module Eᵐᵒᵖ F := by
  letI : SMulCommClass Dᵐᵒᵖ E M := SMulCommClass.symm ..
  exact inferInstanceAs (Module (DomMulAct E) F)

attribute [local instance] rightDualModule

@[simp]
theorem rightDualModule_op_smul_apply (e : E) (p : F) (m : M) : (op e • p) m = p (e • m) := (rfl)

/-- Pointwise scalar multiplication commutes with precomposition on the right dual. -/
theorem rightDualModule_smulCommClass {R : Type*} [DistribSMul R D] [SMulCommClass Dᵐᵒᵖ R D] :
    SMulCommClass R Eᵐᵒᵖ F := ⟨fun _ _ _ ↦ rfl⟩

/-- Precomposition with the outer action is compatible with ground scalars. -/
theorem rightDualModule_isScalarTower (k : Type*) [SMul k E] [SMul k M] [IsScalarTower k E M]
    [DistribSMul k D] [SMulCommClass Dᵐᵒᵖ k D] [LinearMap.CompatibleSMul M D k Dᵐᵒᵖ] :
    IsScalarTower k Eᵐᵒᵖ F where
  smul_assoc r e p := by
    ext m
    rw [← op_unop e, ← op_smul, rightDualModule_op_smul_apply, smul_assoc, p.map_smul_of_tower,
      LinearMap.smul_apply, rightDualModule_op_smul_apply]

end RightDual

variable (E D V X : Type*) [Semiring E] [Semiring D] [AddCommMonoid V]
  [Module D V] [Module Eᵐᵒᵖ V] [SMulCommClass D Eᵐᵒᵖ V] [AddCommMonoid X] [Module D X]

/-- The left action on `D`-linear maps given by precomposition with the right action. -/
@[instance_reducible]
def homModule : Module E (V →ₗ[D] X) := by
  letI : Module Eᵐᵒᵖᵐᵒᵖ (V →ₗ[D] X) :=
    inferInstanceAs (Module (DomMulAct Eᵐᵒᵖ) (V →ₗ[D] X))
  exact Module.compHom _ (RingEquiv.opOp E).toRingHom

attribute [local instance] homModule

@[simp]
theorem homModule_smul_apply (e : E) (g : V →ₗ[D] X) (v : V) :
    (e • g) v = g (op e • v) := (rfl)

/-- Pointwise scalar multiplication commutes with the left action by precomposition. -/
theorem homModule_smulCommClass (k : Type*) [DistribSMul k X] [SMulCommClass D k X] :
    SMulCommClass E k (V →ₗ[D] X) := ⟨fun _ _ _ ↦ rfl⟩

/-- The action by precomposition on `D`-linear maps is compatible with ground scalars. -/
theorem homModule_isScalarTower (k : Type*) [SMul k E] [SMul k V] [IsScalarTower k Eᵐᵒᵖ V]
    [DistribSMul k X] [SMulCommClass D k X] [LinearMap.CompatibleSMul V X k D] :
    IsScalarTower k E (V →ₗ[D] X) where
  smul_assoc r e g := by
    ext v
    rw [homModule_smul_apply, op_smul, smul_assoc, g.map_smul_of_tower, LinearMap.smul_apply,
      homModule_smul_apply]

end TauCeti.OppositeDual
