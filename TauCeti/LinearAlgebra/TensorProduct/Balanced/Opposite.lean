/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Opposite
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Opposite bimodules and reversal of balanced tensors

Over the opposite base the old right action becomes a left action. The new right
action is the old left action transported through the double-opposite ring equivalence.
Reversing factors gives a ground-linear equivalence of the balanced tensor products.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation by
The Tau Ceti contributors, stage 07 (`07-opposite-and-handedness.patch`, Git tree
`ad7fc35852ca0d6fa68f4434d8340adbded12535`).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

universe u v w x

/-- The bimodule over the opposite base obtained by interchanging the two actions. -/
@[expose] def OppositeBimodule (_k : Type u) (_S : Type v) (V : Type w) := V

namespace OppositeBimodule

variable (k : Type u) (S : Type v) (V : Type w)

local notation "O" => OppositeBimodule k S

instance [AddCommMonoid V] : AddCommMonoid (O V) := inferInstanceAs (AddCommMonoid V)
instance [AddCommGroup V] : AddCommGroup (O V) := inferInstanceAs (AddCommGroup V)

instance [Semiring k] [AddCommMonoid V] [Module k V] : Module k (O V) :=
  inferInstanceAs (Module k V)

section Actions

variable [Semiring S] [AddCommMonoid V]

instance [Module Sᵐᵒᵖ V] : Module Sᵐᵒᵖ (O V) := inferInstanceAs (Module Sᵐᵒᵖ V)
instance [Module S V] : Module Sᵐᵒᵖᵐᵒᵖ (O V) := opOpModule S V

section Tower

variable [CommSemiring k] [Algebra k S] [Module k V]

instance [Module Sᵐᵒᵖ V] [IsScalarTower k Sᵐᵒᵖ V] : IsScalarTower k Sᵐᵒᵖ (O V) :=
  inferInstanceAs (IsScalarTower k Sᵐᵒᵖ V)

instance [Module S V] [IsScalarTower k S V] : IsScalarTower k Sᵐᵒᵖᵐᵒᵖ (O V) :=
  isScalarTower_opOpModule (N := V)

end Tower

instance [Module S V] [Module Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V] :
    SMulCommClass Sᵐᵒᵖ Sᵐᵒᵖᵐᵒᵖ (O V) :=
  ⟨fun a b v ↦ (smul_comm b.unop.unop a (show V from v)).symm⟩

section Linear

variable [Semiring k] [Module k V]

/-- The identity on underlying vectors, bundled over the ground semiring. -/
@[expose] def of : V ≃ₗ[k] O V := LinearEquiv.refl k V

@[simp]
theorem of_smul [Module S V] (s : S) (v : V) :
    of k S V (s • v) = op (op s) • of k S V v := (rfl)

@[simp]
theorem of_op_smul [Module Sᵐᵒᵖ V] (s : S) (v : V) :
    of k S V (op s • v) = op s • of k S V v := (rfl)

@[simp]
theorem symm_of_op_smul [Module Sᵐᵒᵖ V] (s : Sᵐᵒᵖ) (v : O V) :
    (of k S V).symm (s • v) = s • (of k S V).symm v := (rfl)

@[simp]
theorem symm_of_opOp_smul [Module S V] (s : Sᵐᵒᵖᵐᵒᵖ) (v : O V) :
    (of k S V).symm (s • v) = s.unop.unop • (of k S V).symm v := (rfl)

end Linear
end Actions

variable (W : Type x) [CommRing k] [Semiring S] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W] [Module Sᵐᵒᵖ V] [Module S W]

local notation "T" => BalancedTensorProduct k S V W
local notation "U" => BalancedTensorProduct k Sᵐᵒᵖ (O W) (O V)
local notation "tm" => BalancedTensorProduct.tmul k S
local notation "ot" => BalancedTensorProduct.tmul k Sᵐᵒᵖ

private def reverseMap : T →ₗ[k] U := by
  let B := (((BalancedTensorProduct.mk k Sᵐᵒᵖ).comp (of k S W).toLinearMap).flip.comp
    (of k S V).toLinearMap)
  apply BalancedTensorProduct.lift B
  intro s v w
  simp only [B, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap,
    BalancedTensorProduct.mk_apply]
  change ot (of k S W w) (of k S V (op s • v)) = ot (of k S W (s • w)) (of k S V v)
  rw [of_smul, of_op_smul, BalancedTensorProduct.balance]

private def unreverseMap : U →ₗ[k] T := by
  let B := (((BalancedTensorProduct.mk k S).comp (of k S V).symm.toLinearMap).flip.comp
    (of k S W).symm.toLinearMap)
  apply BalancedTensorProduct.lift B
  intro s w v
  simp only [B, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap,
    BalancedTensorProduct.mk_apply]
  change tm ((of k S V).symm v) (s.unop • (of k S W).symm w) =
    tm (s • (of k S V).symm v) ((of k S W).symm w)
  exact (BalancedTensorProduct.balance k S s.unop _ _).symm

/-- Reversal carries a balanced tensor over the original base to a tensor in the opposite
order over the opposite base. -/
def tensorEquiv : T ≃ₗ[k] U :=
  LinearEquiv.ofLinearMap (reverseMap k S V W) (unreverseMap k S V W)
    (BalancedTensorProduct.hom_ext fun w v ↦ by simp [reverseMap, unreverseMap])
    (BalancedTensorProduct.hom_ext fun v w ↦ by simp [reverseMap, unreverseMap])

@[simp]
theorem tensorEquiv_tmul (v : V) (w : W) :
    tensorEquiv k S V W (tm v w) = ot (of k S W w) (of k S V v) := by
  simp [tensorEquiv, reverseMap]

@[simp]
theorem tensorEquiv_symm_tmul (w : O W) (v : O V) :
    (tensorEquiv k S V W).symm (ot w v) = tm ((of k S V).symm v) ((of k S W).symm w) := by
  simp [tensorEquiv, unreverseMap]

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule

local instance [Module Sᵐᵒᵖ W] [SMulCommClass Sᵐᵒᵖ k W] : SMulCommClass Sᵐᵒᵖ k (O W) :=
  inferInstanceAs (SMulCommClass Sᵐᵒᵖ k W)

local instance [Module S V] [SMulCommClass S k V] : SMulCommClass Sᵐᵒᵖᵐᵒᵖ k (O V) :=
  ⟨fun a r v ↦ smul_comm a.unop.unop r (show V from v)⟩

/-- Left scaling over the opposite base becomes right scaling of the original tensor. -/
theorem tensorEquiv_symm_smul [Module Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W] [SMulCommClass Sᵐᵒᵖ k W]
    (s : Sᵐᵒᵖ) (z : U) : (tensorEquiv k S V W).symm (s • z) = s • (tensorEquiv k S V W).symm z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w v => rw [BalancedTensorProduct.smul_tmul_left, tensorEquiv_symm_tmul,
      symm_of_op_smul, tensorEquiv_symm_tmul, BalancedTensorProduct.smul_tmul_right]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Right scaling over the opposite base becomes left scaling of the original tensor. -/
theorem tensorEquiv_symm_op_smul [Module S V] [SMulCommClass S Sᵐᵒᵖ V] [SMulCommClass S k V]
    (s : Sᵐᵒᵖᵐᵒᵖ) (z : U) :
    (tensorEquiv k S V W).symm (s • z) = s.unop.unop • (tensorEquiv k S V W).symm z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w v => rw [BalancedTensorProduct.smul_tmul_right, tensorEquiv_symm_tmul,
      symm_of_opOp_smul, tensorEquiv_symm_tmul, BalancedTensorProduct.smul_tmul_left]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

end OppositeBimodule

end TauCeti
