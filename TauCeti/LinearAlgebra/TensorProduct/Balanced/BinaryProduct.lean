/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Binary direct-sum decompositions of balanced tensors

Projecting and reinserting each summand gives natural decompositions in both
arguments, including the four labeled components of a balanced square.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable (k A : Type*) [CommRing k] [Semiring A]
variable (M M' N N' : Type*)
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M']
  [AddCommGroup N] [Module k N] [Module A N]
  [AddCommGroup N'] [Module k N'] [Module A N']

section Left

private def prodLeftOut :
    BalancedTensorProduct k A (M × M') N →ₗ[k]
      BalancedTensorProduct k A M N × BalancedTensorProduct k A M' N :=
  (map (LinearMap.fst k M M') LinearMap.id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).prod
    (map (LinearMap.snd k M M') LinearMap.id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

private def prodLeftIn :
    BalancedTensorProduct k A M N ×
      BalancedTensorProduct k A M' N →ₗ[k]
      BalancedTensorProduct k A (M × M') N :=
  (map (LinearMap.inl k M M') LinearMap.id (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)).coprod
    (map (LinearMap.inr k M M') LinearMap.id (fun _ _ ↦ by simp) (fun _ _ ↦ rfl))

private theorem prodLeftIn_tmul (m : M) (m' : M') (n : N) :
    prodLeftIn k A M M' N (tmul k A m n, tmul k A m' n) =
      tmul k A (m, m') n := by
  simp only [prodLeftIn, LinearMap.coprod_apply]
  erw [map_tmul, map_tmul]
  simp [← add_tmul]

/-- Balanced tensors distribute over a binary direct sum in the first argument. -/
def prodLeft :
    BalancedTensorProduct k A (M × M') N ≃ₗ[k]
      BalancedTensorProduct k A M N × BalancedTensorProduct k A M' N :=
  LinearEquiv.ofLinearMap (prodLeftOut k A M M' N) (prodLeftIn k A M M' N)
    (by
      apply LinearMap.prod_ext <;> apply hom_ext <;> intro m n <;>
        simp only [LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_inr,
          Function.comp_apply, LinearMap.id_comp] <;>
        dsimp only [prodLeftOut, prodLeftIn, LinearMap.prod_apply, LinearMap.coprod_apply,
        Function.prod]
          <;> simp only [map_zero, zero_add, add_zero] <;>
        erw [map_tmul] <;> simp only [LinearMap.prod_apply, Function.prod] <;>
        erw [map_tmul, map_tmul] <;> simp)
    (by
      apply hom_ext
      rintro ⟨m, m'⟩ n
      simp only [LinearMap.comp_apply, LinearMap.id_apply, prodLeftOut, LinearMap.prod_apply,
        Function.prod]
      erw [map_tmul, map_tmul]
      exact prodLeftIn_tmul k A M M' N m m' n)

/-- Splitting a pure tensor projects its first factor to each summand. -/
@[simp] theorem prodLeft_tmul (m : M) (m' : M') (n : N) :
    prodLeft k A M M' N (tmul k A (m, m') n) =
      (tmul k A m n, tmul k A m' n) := by
  simp only [prodLeft, LinearEquiv.coe_ofLinearMap, prodLeftOut, LinearMap.prod_apply,
    Function.prod]
  erw [map_tmul, map_tmul]
  rfl

/-- The inverse inserts a pure tensor from each summand and adds the results. -/
@[simp] theorem prodLeft_symm_tmul (m : M) (m' : M') (n n' : N) :
    (prodLeft k A M M' N).symm (tmul k A m n, tmul k A m' n') =
      tmul k A (m, 0) n + tmul k A (0, m') n' := by
  apply (prodLeft k A M M' N).injective
  simp

end Left

section Right

private def prodRightOut :
    BalancedTensorProduct k A M (N × N') →ₗ[k]
      BalancedTensorProduct k A M N × BalancedTensorProduct k A M N' :=
  (map LinearMap.id (LinearMap.fst k N N') (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).prod
    (map LinearMap.id (LinearMap.snd k N N') (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

private def prodRightIn :
    BalancedTensorProduct k A M N ×
      BalancedTensorProduct k A M N' →ₗ[k]
      BalancedTensorProduct k A M (N × N') :=
  (map LinearMap.id (LinearMap.inl k N N') (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)).coprod
    (map LinearMap.id (LinearMap.inr k N N') (fun _ _ ↦ rfl) (fun _ _ ↦ by simp))

private theorem prodRightIn_tmul (n : N) (n' : N') (m : M) :
    prodRightIn k A M N N' (tmul k A m n, tmul k A m n') =
      tmul k A m (n, n') := by
  simp only [prodRightIn, LinearMap.coprod_apply]
  erw [map_tmul, map_tmul]
  simp [← tmul_add]

/-- Balanced tensors distribute over a binary direct sum in the second argument. -/
def prodRight :
    BalancedTensorProduct k A M (N × N') ≃ₗ[k]
      BalancedTensorProduct k A M N × BalancedTensorProduct k A M N' :=
  LinearEquiv.ofLinearMap (prodRightOut k A M N N') (prodRightIn k A M N N')
    (by
      apply LinearMap.prod_ext <;> apply hom_ext <;> intro m n <;>
        simp only [LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_inr,
          Function.comp_apply, LinearMap.id_comp] <;>
        dsimp only [prodRightOut, prodRightIn, LinearMap.prod_apply, LinearMap.coprod_apply,
        Function.prod]
          <;> simp only [map_zero, zero_add, add_zero] <;>
        erw [map_tmul] <;> simp only [LinearMap.prod_apply, Function.prod] <;>
        erw [map_tmul, map_tmul] <;> simp)
    (by
      apply hom_ext
      rintro m ⟨n, n'⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, prodRightOut, LinearMap.prod_apply,
        Function.prod]
      erw [map_tmul, map_tmul]
      exact prodRightIn_tmul k A M N N' n n' m)

/-- Splitting a pure tensor projects its second factor to each summand. -/
@[simp] theorem prodRight_tmul (n : N) (n' : N') (m : M) :
    prodRight k A M N N' (tmul k A m (n, n')) =
      (tmul k A m n, tmul k A m n') := by
  simp only [prodRight, LinearEquiv.coe_ofLinearMap, prodRightOut, LinearMap.prod_apply,
    Function.prod]
  erw [map_tmul, map_tmul]
  rfl

/-- The inverse inserts a pure tensor from each summand and adds the results. -/
@[simp] theorem prodRight_symm_tmul (m m' : M) (n : N) (n' : N') :
    (prodRight k A M N N').symm (tmul k A m n, tmul k A m' n') =
      tmul k A m (n, 0) + tmul k A m' (0, n') := by
  apply (prodRight k A M N N').injective
  simp

end Right

end TauCeti.BalancedTensorProduct
