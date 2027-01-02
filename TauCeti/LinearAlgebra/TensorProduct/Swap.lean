/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-!
# The swap of a tensor product of two equivalent modules

A linear equivalence `B : M ≃ N` defines the swap `m ⊗ n ↦ B⁻¹ n ⊗ B m` of `M ⊗ N`. It is an
involution, and it does not change if `B` is multiplied by a unit. For `N` the dual of `M`, the
equivalence `B` is a nondegenerate bilinear form on `M`, and no symmetry of this form is needed.

## Main definitions

* `LinearEquiv.tensorSwap`: the swap of `M ⊗ N` defined by `B`.

## Main results

* `LinearEquiv.tensorSwap_tensorSwap`: the swap is an involution.
* `LinearEquiv.tensorSwap_smul`: the swap does not change if `B` is multiplied by a unit.
* `LinearEquiv.tensorSwap_eq_refl`: the swap is the identity if `M` is invertible.
-/

public section

open scoped TensorProduct

namespace LinearEquiv

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The swap of `M ⊗ N` defined by a linear equivalence `B : M ≃ N`: it sends `m ⊗ n` to
`B⁻¹ n ⊗ B m`. -/
noncomputable def tensorSwap (B : M ≃ₗ[R] N) : M ⊗[R] N ≃ₗ[R] M ⊗[R] N :=
  (TensorProduct.comm R M N).trans (TensorProduct.congr B.symm B)

/-- The swap on pure tensors. -/
@[simp]
theorem tensorSwap_tmul (B : M ≃ₗ[R] N) (m : M) (n : N) :
    B.tensorSwap (m ⊗ₜ n) = B.symm n ⊗ₜ B m := by
  simp [tensorSwap]

/-- The swap is the exchange of the factors followed by `B⁻¹ ⊗ B`. -/
theorem toLinearMap_tensorSwap (B : M ≃ₗ[R] N) :
    B.tensorSwap.toLinearMap = TensorProduct.map B.symm.toLinearMap B.toLinearMap ∘ₗ
      (TensorProduct.comm R M N).toLinearMap :=
  TensorProduct.ext' fun m n ↦ by simp

/-- The swap is an involution. -/
@[simp]
theorem tensorSwap_tensorSwap (B : M ≃ₗ[R] N) (x : M ⊗[R] N) :
    B.tensorSwap (B.tensorSwap x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul m n => simp

/-- The swap is its own inverse. -/
@[simp]
theorem tensorSwap_symm (B : M ≃ₗ[R] N) : B.tensorSwap.symm = B.tensorSwap :=
  LinearEquiv.ext fun x ↦ B.tensorSwap.symm_apply_eq.2 (B.tensorSwap_tensorSwap x).symm

/-- The square of the swap is the identity, in the ring of endomorphisms. -/
theorem tensorSwap_mul_self (B : M ≃ₗ[R] N) :
    (B.tensorSwap.toLinearMap * B.tensorSwap.toLinearMap : Module.End R _) = 1 :=
  LinearMap.ext B.tensorSwap_tensorSwap

/-- The swap does not change if `B` is multiplied by a unit. -/
theorem tensorSwap_smul (c : Rˣ) (B : M ≃ₗ[R] N) : (c • B).tensorSwap = B.tensorSwap := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun m n ↦ ?_)
  have h : (c • B).symm n = (↑c⁻¹ : R) • B.symm n := by
    rw [LinearEquiv.symm_apply_eq]
    simp [smul_smul]
  rw [coe_toLinearMap, coe_toLinearMap, tensorSwap_tmul, tensorSwap_tmul, h, LinearEquiv.smul_apply,
    TensorProduct.smul_tmul_smul, Units.inv_mul, one_smul]

/-- On an invertible module, for instance a free module of rank one, the swap is the identity. -/
theorem tensorSwap_eq_refl [Module.Invertible R M] (B : M ≃ₗ[R] N) :
    B.tensorSwap = LinearEquiv.refl R _ := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun m n ↦ ?_)
  obtain ⟨u, rfl⟩ := B.surjective n
  simpa using congrArg (B.toLinearMap.lTensor M) (Module.Invertible.tmul_comm (m₁ := u) (m₂ := m))

end LinearEquiv
