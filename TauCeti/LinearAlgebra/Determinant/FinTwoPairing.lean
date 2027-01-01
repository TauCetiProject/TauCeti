/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import TauCeti.LinearAlgebra.Determinant.Cons
import TauCeti.LinearAlgebra.Basis.Expansion
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# The determinant self-duality of a free module of rank two

Let `M` be a module over a commutative ring `R` with a basis `(b₀, b₁)`. The determinant form
`v ⊗ w ↦ det_b (v, w) = v₀ w₁ - v₁ w₀` and the vector `b₁ ⊗ b₀ - b₀ ⊗ b₁` make `M` its own dual:
they satisfy the two zigzag equations.

## Main definitions

* `Module.Basis.detCap`: the determinant form, as a linear form on `M ⊗[R] M`.
* `Module.Basis.detCup`: the linear map `R →ₗ[R] M ⊗[R] M` with value `b₁ ⊗ b₀ - b₀ ⊗ b₁` at `1`.

## Main results

* `Module.Basis.detCap_rTensor_comp_detCup_lTensor`,
  `Module.Basis.detCap_lTensor_comp_detCup_rTensor`: the zigzag equations.
* `Module.Basis.detCap_comp_detCup`: the form takes the value `-2` at the vector.
* `Module.Basis.comm_eq_id_add_detCup_comp_detCap`: the flip of `M ⊗[R] M` is the identity plus the
  form followed by the vector.
-/

public section

open scoped TensorProduct

namespace Module.Basis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M)

/-- The linear map `1 ↦ b₁ ⊗ b₀ - b₀ ⊗ b₁`. -/
noncomputable def detCup : R →ₗ[R] M ⊗[R] M :=
  LinearMap.toSpanSingleton R _ (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1)

/-- The determinant form `v ⊗ w ↦ v₀ w₁ - v₁ w₀`, as a linear form on the tensor square. -/
noncomputable def detCap : M ⊗[R] M →ₗ[R] R :=
  TensorProduct.lift b.det.toMultilinearMap.toBilinMap

@[simp]
theorem detCup_apply (r : R) : b.detCup r = r • (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) :=
  LinearMap.toSpanSingleton_apply _ _ _ _

/-- The form `detCap` is the determinant of two vectors. -/
theorem detCap_tmul_eq_det (v w : M) : b.detCap (v ⊗ₜ w) = b.det ![v, w] :=
  (TensorProduct.lift.tmul v w).trans (MultilinearMap.toBilinMap_apply _ v w)

@[simp]
theorem detCap_tmul (v w : M) :
    b.detCap (v ⊗ₜ w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := by
  rw [detCap_tmul_eq_det, det_vecCons_fin_two]

private theorem zigzag_left (v : M) :
    b.detCap.rTensor M
      ((TensorProduct.assoc R M M M).symm (v ⊗ₜ (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1))) = 1 ⊗ₜ v := by
  refine (TensorProduct.lid R M).injective ?_
  simpa [TensorProduct.tmul_sub] using b.repr_smul_add_repr_smul zero_ne_one v

private theorem zigzag_right (v : M) :
    b.detCap.lTensor M
      (TensorProduct.assoc R M M M ((b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) ⊗ₜ v)) = v ⊗ₜ 1 := by
  refine (TensorProduct.rid R M).injective ?_
  simpa [TensorProduct.sub_tmul, add_comm] using b.repr_smul_add_repr_smul zero_ne_one v

/-- **The first zigzag equation** of the determinant self-duality. -/
theorem detCap_rTensor_comp_detCup_lTensor :
    b.detCap.rTensor M ∘ₗ (TensorProduct.assoc R M M M).symm.toLinearMap ∘ₗ b.detCup.lTensor M =
      (TensorProduct.lid R M).symm.toLinearMap ∘ₗ (TensorProduct.rid R M).toLinearMap :=
  TensorProduct.ext' fun v r ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
      detCup_apply, TensorProduct.tmul_smul, map_smul, zigzag_left, TensorProduct.rid_tmul,
      TensorProduct.lid_symm_apply]

/-- **The second zigzag equation** of the determinant self-duality. -/
theorem detCap_lTensor_comp_detCup_rTensor :
    b.detCap.lTensor M ∘ₗ (TensorProduct.assoc R M M M).toLinearMap ∘ₗ b.detCup.rTensor M =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap :=
  TensorProduct.ext' fun r v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      detCup_apply, ← TensorProduct.smul_tmul', map_smul, zigzag_right, TensorProduct.lid_tmul,
      TensorProduct.rid_symm_apply]

/-- The closed circle of the determinant self-duality is `-2`. -/
theorem detCap_comp_detCup : b.detCap ∘ₗ b.detCup = (-2 : R) • LinearMap.id := by
  refine LinearMap.ext_ring ?_
  simp
  norm_num

/-- **The flip of `M ⊗ M` is the identity plus the determinant form followed by the vector
`b₁ ⊗ b₀ - b₀ ⊗ b₁`.** -/
theorem comm_eq_id_add_detCup_comp_detCap :
    (TensorProduct.comm R M M).toLinearMap = LinearMap.id + b.detCup ∘ₗ b.detCap := by
  refine TensorProduct.ext <| b.ext fun i ↦ b.ext fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

end Module.Basis
