/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.LeftDual
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic

/-!
# Changing the handedness of the ordered tensor pairing

A left-linear form becomes right-linear on the opposite bimodule after opposing its
values. On balanced tensor squares this change of dual, together with reversal of both
arguments, identifies the left pairing with the right pairing over the opposite base.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation by
The Tau Ceti contributors, stage 07 (`07-opposite-and-handedness.patch`, Git tree
`ad7fc35852ca0d6fa68f4434d8340adbded12535`).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.OppositeBimodule

open scoped BimoduleLeftDual BimoduleRightDual

universe u v w

variable (k : Type u) (S : Type v) (V : Type w)

local notation "O" => OppositeBimodule k S
local notation "L" => Module.Dual S V
local notation "D" => BimoduleRightDual Sᵐᵒᵖ (O V)
local notation "e" => OppositeBimodule.of k S

section Dual

variable [Semiring S] [AddCommMonoid V] [Module S V]

attribute [local instance] RingHomInvPair.of_ringEquiv

private def leftDualAddEquiv : O L ≃+ D := by
  let eV : V ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.opOp S)] O V :=
    opOpSemilinearEquiv (A := S) (N := V)
  let eS := (RingEquiv.opOp S).toSemilinearEquiv
  let transport : L ≃+ Module.Dual Sᵐᵒᵖᵐᵒᵖ (O V) := eV.arrowCongrAddEquiv eS
  exact transport.trans (opDualCodomainEquiv Sᵐᵒᵖ (O V)).symm.toAddEquiv

variable [CommSemiring k] [Algebra k S]

private theorem leftDualAddEquiv_apply (f : O L) (x : O V) :
    leftDualAddEquiv k S V f x = op ((e L).symm f (show V from x)) := by
  simp only [leftDualAddEquiv]
  change (opDualCodomainEquiv Sᵐᵒᵖ (O V)).symm _ x = _
  simp only [opDualCodomainEquiv_symm_apply, LinearEquiv.arrowCongrAddEquiv,
    Equiv.coe_fn_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact congrArg (fun y : V ↦ op ((e L).symm f y))
    (opOpSemilinearEquiv_symm_apply (A := S) (show V from x))

/-- Opposing the values turns a left form into a right form over the opposite base. -/
def leftDualEquiv : O L ≃ₗ[k] D where
  __ := leftDualAddEquiv k S V
  map_smul' r f := LinearMap.ext fun x ↦ by
    change leftDualAddEquiv k S V (r • f) x = (r • leftDualAddEquiv k S V f) x
    rw [LinearMap.smul_apply, leftDualAddEquiv_apply, leftDualAddEquiv_apply, map_smul,
      LinearMap.smul_apply, MulOpposite.op_smul]

@[simp]
theorem leftDualEquiv_apply (f : O L) (x : O V) :
    leftDualEquiv k S V f x = op ((e L).symm f (show V from x)) :=
  leftDualAddEquiv_apply k S V f x

/-- The change of dual preserves the value action of the opposite base. -/
theorem leftDualEquiv_smul (s : Sᵐᵒᵖ) (f : O L) :
    leftDualEquiv k S V (s • f) = s • leftDualEquiv k S V f := by
  apply LinearMap.ext
  intro x
  change leftDualAddEquiv k S V (s • f) x = (s • leftDualAddEquiv k S V f) x
  rw [LinearMap.smul_apply, leftDualAddEquiv_apply, leftDualAddEquiv_apply, symm_of_op_smul,
    LinearMap.smul_apply]
  rfl

variable [Module Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

/-- The change of dual preserves the argument action of the double-opposite base. -/
theorem leftDualEquiv_op_smul (s : Sᵐᵒᵖ) (f : O L) :
    leftDualEquiv k S V (op s • f) = op s • leftDualEquiv k S V f := by
  apply LinearMap.ext
  intro x
  rw [BimoduleRightDual.op_smul_apply]
  change leftDualAddEquiv k S V (op s • f) x = leftDualAddEquiv k S V f (s • x)
  rw [leftDualAddEquiv_apply, leftDualAddEquiv_apply, symm_of_opOp_smul,
    BimoduleLeftDual.smul_apply, unop_op, op_unop]
  rfl

end Dual

section DualTensor

variable [CommRing k] [Ring S] [Algebra k S] [AddCommMonoid V]
  [Module S V] [Module Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

/-- Change of generators from the opposite left dual to the right dual over the opposite base. -/
def leftDualTensorEquiv : BalancedTensorProduct k Sᵐᵒᵖ (O L) (O L) ≃ₗ[k]
    BalancedTensorProduct k Sᵐᵒᵖ D D :=
  BalancedTensorProduct.congr (leftDualEquiv k S V) (leftDualEquiv k S V)
    (leftDualEquiv_op_smul k S V) (leftDualEquiv_smul k S V)

@[simp]
theorem leftDualTensorEquiv_tmul (f g : O L) :
    leftDualTensorEquiv k S V (BalancedTensorProduct.tmul k Sᵐᵒᵖ f g) =
      BalancedTensorProduct.tmul k Sᵐᵒᵖ (leftDualEquiv k S V f) (leftDualEquiv k S V g) :=
  BalancedTensorProduct.congr_tmul ..

end DualTensor

variable [CommRing k] [Ring S] [Algebra k S] [AddCommGroup V] [Module k V]
  [Module S V] [Module Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V]

local notation "pRev" => tensorEquiv k S V V
local notation "dRev" => tensorEquiv k S L L

/-- Reversing both balanced squares turns left evaluation into opposed right evaluation. -/
theorem rightPair_leftDualTensorEquiv (z : BalancedTensorProduct k Sᵐᵒᵖ (O L) (O L))
    (p : BalancedTensorProduct k Sᵐᵒᵖ (O V) (O V)) :
    BimoduleRightDual.tensorBimoduleMap k Sᵐᵒᵖ (O V) (O V) (leftDualTensorEquiv k S V z) p =
      op (BimoduleLeftDual.tensorBimoduleMap k S V V ((dRev).symm z) ((pRev).symm p)) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f g => induction p using BalancedTensorProduct.induction_on with
    | ht x y =>
      simp only [leftDualTensorEquiv_tmul, BimoduleRightDual.tensorBimoduleMap_tmul_tmul,
        tensorEquiv_symm_tmul, BimoduleLeftDual.tensorBimoduleMap_tmul_tmul, leftDualEquiv_apply]
      rfl
    | ha x y hx hy => simp only [map_add, op_add, hx, hy]
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, op_add, hx, hy]

end TauCeti.OppositeBimodule
