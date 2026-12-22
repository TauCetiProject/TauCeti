/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product
import Mathlib.Tactic.LinearCombination

/-!
# The self-duality of a rank two comodule of determinant one

Let `M` be a comodule over a commutative bialgebra which is free of rank two, with a basis
`(b₀, b₁)` whose coefficient matrix has determinant one. The vector `b₁ ⊗ b₀ - b₀ ⊗ b₁` is invariant
and the form `(v, w) ↦ v₀ w₁ - v₁ w₀` is equivariant. They satisfy the zigzag equations, so `M` is
its own dual in the category of finitely generated comodules, and the closed circle, the form
evaluated at the vector, is `-2`.

The standard representation of `SL₂` is the main example, in
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardPairing`.

## Main definitions

* `TauCeti.FGComoduleCat.detPairing`: the self-duality of a rank two comodule of determinant one.

## Main results

* `TauCeti.FGComoduleCat.detPairing_coevaluation_apply`,
  `TauCeti.FGComoduleCat.detPairing_evaluation_tmul`: its coevaluation and its evaluation.
* `TauCeti.FGComoduleCat.detPairing_circle`: its closed circle is `-2`.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace TauCeti

universe u v

namespace FGComoduleCat

attribute [local instance] Comodule.tensor

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [Bialgebra R C]
  {M : Type u} [AddCommGroup M] [Module R M] [Comodule R C M] (b : Basis (Fin 2) R M)

/-- The linear map `1 ↦ b₁ ⊗ b₀ - b₀ ⊗ b₁`. -/
private noncomputable def detCup : R →ₗ[R] M ⊗[R] M :=
  LinearMap.toSpanSingleton R _ (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1)

/-- The linear form `v ⊗ w ↦ v₀ w₁ - v₁ w₀`. -/
private noncomputable def detCap : M ⊗[R] M →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (b.coord 0) (b.coord 1) -
    LinearMap.mul' R R ∘ₗ TensorProduct.map (b.coord 1) (b.coord 0)

private theorem detCup_apply (r : R) : detCup b r = r • (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) := by
  simp [detCup]

private theorem detCap_tmul (v w : M) :
    detCap b (v ⊗ₜ w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := by
  simp [detCap]

private theorem detCap_zero_tmul (v : M) : detCap b (b 0 ⊗ₜ v) = b.repr v 1 := by
  simp [detCap_tmul]

private theorem detCap_one_tmul (v : M) : detCap b (b 1 ⊗ₜ v) = -b.repr v 0 := by
  simp [detCap_tmul]

private theorem detCap_tmul_zero (v : M) : detCap b (v ⊗ₜ b 0) = -b.repr v 1 := by
  simp [detCap_tmul]

private theorem detCap_tmul_one (v : M) : detCap b (v ⊗ₜ b 1) = b.repr v 0 := by
  simp [detCap_tmul]

private theorem repr_smul_add_repr_smul (v : M) : b.repr v 0 • b 0 + b.repr v 1 • b 1 = v := by
  rw [← Fin.sum_univ_two fun i ↦ b.repr v i • b i, b.sum_repr]

private theorem zigzag_left (v : M) :
    (detCap b).rTensor M
      ((TensorProduct.assoc R M M M).symm (v ⊗ₜ (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1))) = 1 ⊗ₜ v := by
  have h (r : R) (x : M) : r ⊗ₜ[R] x = 1 ⊗ₜ (r • x) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [TensorProduct.tmul_sub, map_sub, map_sub, TensorProduct.assoc_symm_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    detCap_tmul_one, detCap_tmul_zero, h, h (-_), ← TensorProduct.tmul_sub, neg_smul,
    sub_neg_eq_add, repr_smul_add_repr_smul]

private theorem zigzag_right (v : M) :
    (detCap b).lTensor M
      (TensorProduct.assoc R M M M ((b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) ⊗ₜ v)) = v ⊗ₜ 1 := by
  have h (r : R) (x : M) : x ⊗ₜ[R] r = (r • x) ⊗ₜ 1 := by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [TensorProduct.sub_tmul, map_sub, map_sub, TensorProduct.assoc_tmul,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    detCap_zero_tmul, detCap_one_tmul, h, h (-_), ← TensorProduct.sub_tmul, neg_smul,
    sub_neg_eq_add, add_comm, repr_smul_add_repr_smul]

private theorem detCap_rTensor_comp_detCup_lTensor :
    (detCap b).rTensor M ∘ₗ (TensorProduct.assoc R M M M).symm.toLinearMap ∘ₗ
        (detCup b).lTensor M =
      (TensorProduct.lid R M).symm.toLinearMap ∘ₗ (TensorProduct.rid R M).toLinearMap :=
  TensorProduct.ext' fun v r ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
      detCup_apply, TensorProduct.tmul_smul, map_smul, zigzag_left, TensorProduct.rid_tmul,
      TensorProduct.lid_symm_apply]

private theorem detCap_lTensor_comp_detCup_rTensor :
    (detCap b).lTensor M ∘ₗ (TensorProduct.assoc R M M M).toLinearMap ∘ₗ (detCup b).rTensor M =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap :=
  TensorProduct.ext' fun r v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      detCup_apply, ← TensorProduct.smul_tmul', map_smul, zigzag_right, TensorProduct.lid_tmul,
      TensorProduct.rid_symm_apply]

variable {b}

/-- The vector `b₁ ⊗ b₀ - b₀ ⊗ b₁` is invariant. -/
private theorem coact_detCup_one (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) =
      (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) ⊗ₜ[R] (1 : C) := by
  rw [map_sub, Comodule.tensor_coact_basis_tmul_basis, Comodule.tensor_coact_basis_tmul_basis]
  rw [Matrix.det_fin_two] at h
  generalize Comodule.coefficientMatrix (C := C) b = c at h ⊢
  have h00 : c 0 1 * c 0 0 = c 0 0 * c 0 1 := mul_comm _ _
  have h01 : c 0 1 * c 1 0 = c 0 0 * c 1 1 - 1 := by linear_combination -h
  have h10 : c 1 1 * c 0 0 = c 1 0 * c 0 1 + 1 := by linear_combination h
  have h11 : c 1 1 * c 1 0 = c 1 0 * c 1 1 := mul_comm _ _
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul]
  abel

/-- The form `v ⊗ w ↦ v₀ w₁ - v₁ w₀` is invariant. -/
private theorem map_detCap_coact (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (i j : Fin 2) :
    TensorProduct.map (detCap b) LinearMap.id
        (Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b i ⊗ₜ b j)) =
      detCap b (b i ⊗ₜ b j) ⊗ₜ[R] (1 : C) := by
  have h00 : detCap b (b 0 ⊗ₜ b 0) = 0 := by simp [detCap_zero_tmul]
  have h01 : detCap b (b 0 ⊗ₜ b 1) = 1 := by simp [detCap_zero_tmul]
  have h10 : detCap b (b 1 ⊗ₜ b 0) = -1 := by simp [detCap_one_tmul]
  have h11 : detCap b (b 1 ⊗ₜ b 1) = 0 := by simp [detCap_one_tmul]
  rw [Comodule.tensor_coact_basis_tmul_basis]
  rw [Matrix.det_fin_two] at h
  generalize Comodule.coefficientMatrix (C := C) b = c at h ⊢
  simp only [Fin.sum_univ_two, map_add, TensorProduct.map_tmul, LinearMap.id_apply, h00, h01, h10,
    h11, TensorProduct.zero_tmul, zero_add, add_zero, TensorProduct.neg_tmul,
    ← TensorProduct.tmul_neg, ← TensorProduct.tmul_add, ← sub_eq_add_neg]
  revert i j
  simp only [Fin.forall_fin_two, h00, h01, h10, h11, TensorProduct.zero_tmul,
    TensorProduct.neg_tmul, ← TensorProduct.tmul_neg]
  have h0 (i : Fin 2) : c 0 i * c 1 i - c 1 i * c 0 i = 0 := by ring
  refine ⟨⟨?_, congrArg _ ?_⟩, congrArg _ ?_, ?_⟩
  · rw [h0, TensorProduct.tmul_zero]
  · linear_combination h
  · linear_combination -h
  · rw [h0, TensorProduct.tmul_zero]

/-- The invariant vector, as a morphism of comodules from the trivial comodule. -/
private noncomputable def detCupHom (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    letI := Comodule.trivial (R := R) (C := C) (M := R)
    Comodule.Hom R C R (M ⊗[R] M) :=
  letI := Comodule.trivial (R := R) (C := C) (M := R)
  { detCup b with
    map_coact := LinearMap.ext_ring <| by
      simpa [Comodule.trivial_coact_apply, detCup_apply] using (coact_detCup_one h).symm }

/-- The invariant form, as a morphism of comodules to the trivial comodule. -/
private noncomputable def detCapHom (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    letI := Comodule.trivial (R := R) (C := C) (M := R)
    Comodule.Hom R C (M ⊗[R] M) R :=
  letI := Comodule.trivial (R := R) (C := C) (M := R)
  { detCap b with
    map_coact := TensorProduct.ext <| b.ext fun i ↦ b.ext fun j ↦ by
      simpa [Comodule.trivial_coact_apply, detCap_tmul, TensorProduct.sub_tmul] using
        map_detCap_coact h i j }

variable [Module.Finite R M]

/-- **The self-duality of a rank two comodule of determinant one**: the coevaluation is
`1 ↦ b₁ ⊗ b₀ - b₀ ⊗ b₁` and the evaluation is `v ⊗ w ↦ v₀ w₁ - v₁ w₀`. -/
@[instance_reducible]
noncomputable def detPairing (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    ExactPairing (of (R := R) (C := C) M : FGComoduleCat.{u, v, u} R C)
      (of (R := R) (C := C) M) where
  coevaluation' := ⟨detCupHom h⟩
  evaluation' := ⟨detCapHom h⟩
  coevaluation_evaluation' := by
    refine hom_ext_toLinearMap ?_
    rw [← id_tensorHom, ← tensorHom_id]
    simp only [toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
      associator_inv_toLinearMap, rightUnitor_hom_toLinearMap, leftUnitor_inv_toLinearMap,
      LinearMap.comp_assoc]
    exact detCap_rTensor_comp_detCup_lTensor b
  evaluation_coevaluation' := by
    refine hom_ext_toLinearMap ?_
    rw [← id_tensorHom, ← tensorHom_id]
    simp only [toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
      associator_hom_toLinearMap, leftUnitor_hom_toLinearMap, rightUnitor_inv_toLinearMap,
      LinearMap.comp_assoc]
    exact detCap_lTensor_comp_detCup_rTensor b

-- The morphisms in `detPairing` are the maps `detCup b` and `detCap b`, wrapped as morphisms of
-- finitely generated comodules. Applying the wrapped map is applying the map, by definition. The
-- next three proofs use this.

/-- The coevaluation of `detPairing`. -/
@[simp]
theorem detPairing_coevaluation_apply (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (r : R) :
    (detPairing h).coevaluation' r = r • (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) :=
  detCup_apply b r

/-- The evaluation of `detPairing`. -/
@[simp]
theorem detPairing_evaluation_tmul (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (v w : M) :
    (detPairing h).evaluation' (v ⊗ₜ[R] w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 :=
  detCap_tmul b v w

/-- **The closed circle of a rank two comodule of determinant one is `-2`.** -/
theorem detPairing_circle (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    (detPairing h).coevaluation' ≫ (detPairing h).evaluation' =
      (-2 : R) • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} R C)) := by
  have hc : detCap b (detCup b 1) = (-2 : R) • (1 : R) := by
    rw [detCup_apply, one_smul, map_sub, detCap_one_tmul, detCap_zero_tmul, b.repr_self,
      b.repr_self]
    norm_num
  refine hom_ext_toLinearMap (LinearMap.ext_ring ?_)
  rw [toLinearMap_comp, LinearMap.comp_apply, hom_smul, ComoduleCat.toLinearMap_smul,
    toLinearMap_id, LinearMap.smul_apply, LinearMap.id_apply]
  exact hc

end FGComoduleCat

end TauCeti
