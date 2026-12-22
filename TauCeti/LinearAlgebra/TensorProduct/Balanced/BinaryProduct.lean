/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Binary direct-sum decompositions of balanced tensors

Projecting and reinserting each summand gives natural decompositions in both
arguments. The two decompositions combine to split a balanced square into four components.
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

@[simp] private theorem prodLeftOut_tmul (m : M) (m' : M') (n : N) :
    prodLeftOut k A M M' N (tmul k A (m, m') n) =
      (tmul k A m n, tmul k A m' n) := by
  exact Prod.ext (map_tmul _ _ _ _ _ _) (map_tmul _ _ _ _ _ _)

@[simp] private theorem prodLeftIn_tmul (m : M) (m' : M') (n n' : N) :
    prodLeftIn k A M M' N (tmul k A m n, tmul k A m' n') =
      tmul k A (m, 0) n + tmul k A (0, m') n' := by
  exact congrArg₂ (fun x y : BalancedTensorProduct k A (M × M') N ↦ x + y)
    (map_tmul _ _ _ _ _ _) (map_tmul _ _ _ _ _ _)

@[simp] private theorem prodLeftIn_inl_tmul (m : M) (n : N) :
    prodLeftIn k A M M' N (tmul k A m n, 0) = tmul k A (m, 0) n := by
  simpa [Prod.mk_zero_zero] using prodLeftIn_tmul k A M M' N m 0 n n

@[simp] private theorem prodLeftIn_inr_tmul (m' : M') (n : N) :
    prodLeftIn k A M M' N (0, tmul k A m' n) = tmul k A (0, m') n := by
  simpa [Prod.mk_zero_zero] using prodLeftIn_tmul k A M M' N 0 m' n n

/-- Balanced tensors distribute over a binary direct sum in the first argument. -/
def prodLeft :
    BalancedTensorProduct k A (M × M') N ≃ₗ[k]
      BalancedTensorProduct k A M N × BalancedTensorProduct k A M' N :=
  LinearEquiv.ofLinearMap (prodLeftOut k A M M' N) (prodLeftIn k A M M' N)
    (by
      apply LinearMap.prod_ext <;> apply hom_ext <;> intro m n <;>
        simp)
    (by
      apply hom_ext
      rintro ⟨m, m'⟩ n
      simp [← add_tmul])

/-- Splitting a pure tensor projects its first factor to each summand. -/
@[simp] theorem prodLeft_tmul (m : M) (m' : M') (n : N) :
    prodLeft k A M M' N (tmul k A (m, m') n) =
      (tmul k A m n, tmul k A m' n) := by
  simp [prodLeft]

/-- The inverse inserts a pure tensor from each summand and adds the results. -/
@[simp] theorem prodLeft_symm_tmul (m : M) (m' : M') (n n' : N) :
    (prodLeft k A M M' N).symm (tmul k A m n, tmul k A m' n') =
      tmul k A (m, 0) n + tmul k A (0, m') n' := by
  apply (prodLeft k A M M' N).injective
  simp

end Left

section Right

/-- Balanced tensors distribute over a binary direct sum in the second argument. -/
def prodRight :
    BalancedTensorProduct k A M (N × N') ≃ₗ[k]
      BalancedTensorProduct k A M N × BalancedTensorProduct k A M N' :=
  OppositeBimodule.tensorEquiv k A M (N × N') ≪≫ₗ
    congr ((OppositeBimodule.of k A (N × N')).symm ≪≫ₗ
        (OppositeBimodule.of k A N).prodCongr (OppositeBimodule.of k A N'))
      (LinearEquiv.refl k (OppositeBimodule k A M))
      (fun a n ↦ by
        apply ((OppositeBimodule.of k A N).prodCongr
          (OppositeBimodule.of k A N')).symm.injective
        simp)
      (fun _ _ ↦ by simp only [LinearEquiv.refl_apply]) ≪≫ₗ
    prodLeft k Aᵐᵒᵖ (OppositeBimodule k A N) (OppositeBimodule k A N')
      (OppositeBimodule k A M) ≪≫ₗ
    (OppositeBimodule.tensorEquiv k A M N).symm.prodCongr
      (OppositeBimodule.tensorEquiv k A M N').symm

/-- Splitting a pure tensor projects its second factor to each summand. -/
@[simp] theorem prodRight_tmul (n : N) (n' : N') (m : M) :
    prodRight k A M N N' (tmul k A m (n, n')) =
      (tmul k A m n, tmul k A m n') := by
  let f := prodLeft k Aᵐᵒᵖ (OppositeBimodule k A N) (OppositeBimodule k A N')
    (OppositeBimodule k A M) ≪≫ₗ
    (OppositeBimodule.tensorEquiv k A M N).symm.prodCongr
      (OppositeBimodule.tensorEquiv k A M N').symm
  calc
    _ = f (tmul k Aᵐᵒᵖ
        (OppositeBimodule.of k A N n, OppositeBimodule.of k A N' n')
        (OppositeBimodule.of k A M m)) := by
      simp only [prodRight, LinearEquiv.trans_apply, OppositeBimodule.tensorEquiv_tmul]
      -- Apply the computation directly to retain the congruence's equivariance witnesses.
      refine congrArg f ((congr_tmul (k := k) (A := Aᵐᵒᵖ) _ _ _ _ _ _).trans ?_)
      simp
    _ = _ := by simp [f]

/-- The inverse inserts a pure tensor from each summand and adds the results. -/
@[simp] theorem prodRight_symm_tmul (m m' : M) (n : N) (n' : N') :
    (prodRight k A M N N').symm (tmul k A m n, tmul k A m' n') =
      tmul k A m (n, 0) + tmul k A m' (0, n') := by
  apply (prodRight k A M N N').injective
  simp

end Right

end TauCeti.BalancedTensorProduct
