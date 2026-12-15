/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Opposite
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Reversal of balanced tensors over the opposite base

Over the opposite base the old right action becomes a left action. The new right
action is the old left action transported through the double-opposite ring equivalence.
Reversing factors gives a ground-linear equivalence of the balanced tensor products
(`TauCeti.OppositeBimodule.tensorEquiv`). When the second factor already carries the compatible
right action over the opposite base, the reversal lands in the original modules
(`TauCeti.BalancedTensorProduct.reverseEquiv`).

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

namespace OppositeBimodule

variable (k : Type u) (S : Type v) (V : Type w)

local notation "O" => OppositeBimodule k S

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
    BalancedTensorProduct.mk_apply, of_op_smul, of_smul]
  exact (BalancedTensorProduct.balance k Sᵐᵒᵖ (op s) _ _).symm

private def unreverseMap : U →ₗ[k] T := by
  let B := (((BalancedTensorProduct.mk k S).comp (of k S V).symm.toLinearMap).flip.comp
    (of k S W).symm.toLinearMap)
  apply BalancedTensorProduct.lift B
  intro s w v
  simp only [B, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap,
    BalancedTensorProduct.mk_apply, of_symm_apply, carrierAddEquiv_op_smul,
    carrierAddEquiv_opOp_smul, unop_op]
  rw [← BalancedTensorProduct.balance k S s.unop, op_unop]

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
    (tensorEquiv k S V W).symm (ot w v) =
      tm (carrierAddEquiv k S V v) (carrierAddEquiv k S W w) := by
  simp [tensorEquiv, unreverseMap]

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule

/-- Left scaling over the opposite base becomes right scaling of the original tensor. -/
@[simp]
theorem tensorEquiv_symm_smul [Module Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W] [SMulCommClass Sᵐᵒᵖ k W]
    (s : Sᵐᵒᵖ) (z : U) : (tensorEquiv k S V W).symm (s • z) = s • (tensorEquiv k S V W).symm z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w v => simp only [BalancedTensorProduct.smul_tmul_left, tensorEquiv_symm_tmul,
      carrierAddEquiv_op_smul, BalancedTensorProduct.smul_tmul_right]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Right scaling over the opposite base becomes left scaling of the original tensor. -/
@[simp]
theorem tensorEquiv_symm_op_smul [Module S V] [SMulCommClass S Sᵐᵒᵖ V] [SMulCommClass S k V]
    (s : Sᵐᵒᵖᵐᵒᵖ) (z : U) :
    (tensorEquiv k S V W).symm (s • z) = s.unop.unop • (tensorEquiv k S V W).symm z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w v => simp only [BalancedTensorProduct.smul_tmul_right, tensorEquiv_symm_tmul,
      carrierAddEquiv_opOp_smul, BalancedTensorProduct.smul_tmul_left]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

end OppositeBimodule

namespace BalancedTensorProduct

variable (k : Type u) (S : Type v) {V : Type w} {W : Type x} [CommRing k] [Semiring S]
  [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W] [Module Sᵐᵒᵖ V] [Module S W]
  [Module Sᵐᵒᵖᵐᵒᵖ W]

/-- Reversing the factors identifies `V ⊗_S W` with `W ⊗_{Sᵐᵒᵖ} V`, for a left `S`-module `W` that
already carries the compatible right `Sᵐᵒᵖ`-action (the action of `op (op s)` is that of `s`). This
is `OppositeBimodule.tensorEquiv` followed by the identification of the opposite bimodules with the
original modules. -/
def reverseEquiv (h : ∀ (s : S) (w : W), op (op s) • w = s • w) :
    BalancedTensorProduct k S V W ≃ₗ[k] BalancedTensorProduct k Sᵐᵒᵖ W V :=
  (OppositeBimodule.tensorEquiv k S V W).trans
    (congr (OppositeBimodule.of k S W).symm (OppositeBimodule.of k S V).symm
      (fun s w ↦ by
        simp only [OppositeBimodule.of_symm_apply, OppositeBimodule.carrierAddEquiv_opOp_smul,
          unop_op, ← h, op_unop])
      fun s v ↦ by
        simp only [OppositeBimodule.of_symm_apply, OppositeBimodule.carrierAddEquiv_op_smul])

@[simp]
theorem reverseEquiv_tmul (h : ∀ (s : S) (w : W), op (op s) • w = s • w) (v : V) (w : W) :
    reverseEquiv k S h (tmul k S v w) = tmul k Sᵐᵒᵖ w v := by
  simp [reverseEquiv]

@[simp]
theorem reverseEquiv_symm_tmul (h : ∀ (s : S) (w : W), op (op s) • w = s • w) (w : W) (v : V) :
    (reverseEquiv k S h).symm (tmul k Sᵐᵒᵖ w v) = tmul k S v w := by
  simp [reverseEquiv]

/-- Reversing the factors is natural: reversing `f ⊗ g` gives `g ⊗ f`. -/
theorem reverseEquiv_map {V' : Type*} {W' : Type*} [AddCommGroup V'] [AddCommGroup W']
    [Module k V'] [Module k W'] [Module Sᵐᵒᵖ V'] [Module S W'] [Module Sᵐᵒᵖᵐᵒᵖ W']
    (h : ∀ (s : S) (w : W), op (op s) • w = s • w)
    (h' : ∀ (s : S) (w : W'), op (op s) • w = s • w) (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (hf : ∀ (s : S) v, f (op s • v) = op s • f v) (hg : ∀ (s : S) w, g (s • w) = s • g w)
    (x : BalancedTensorProduct k S V W) :
    reverseEquiv k S h' (map f g hf hg x) =
      map g f (fun s w ↦ by rw [← op_unop s, h, hg, h'])
        (fun s v ↦ by rw [← op_unop s, hf]) (reverseEquiv k S h x) := by
  induction x using BalancedTensorProduct.induction_on with
  | ht v w => simp only [map_tmul, reverseEquiv_tmul]
  | ha x y hx hy => simp only [map_add, hx, hy]

end BalancedTensorProduct

end TauCeti
