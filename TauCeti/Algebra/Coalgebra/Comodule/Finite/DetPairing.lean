/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix

/-!
# The self-duality of a rank two comodule of determinant one

Let `M` be a comodule over a commutative bialgebra which is free of rank two, with a basis
`(b₀, b₁)` whose coefficient matrix has determinant one. The vector `b₁ ⊗ b₀ - b₀ ⊗ b₁` is invariant
and the form `(v, w) ↦ v₀ w₁ - v₁ w₀` is equivariant. They satisfy the zigzag equations, so `M` is
its own dual in the category of finitely generated comodules, and the closed circle, the form
evaluated at the vector, is `-2`.

The standard representation of `SL₂` is the main example. Its closed circle `-2` is the loop value
at which the Temperley–Lieb category describes the representations of `SL₂`.

## Main definitions

* `TauCeti.FGComoduleCat.detPairing`: the self-duality of a rank two comodule of determinant one.
* `TauCeti.SpecialLinear.standardPairing`: the self-duality of the standard representation of
  `SL₂`.

## Main results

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

private theorem detCup_one : detCup b 1 = b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1 := by
  simp [detCup]

private theorem detCap_tmul (v w : M) :
    detCap b (v ⊗ₜ w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := by
  simp [detCap]

private theorem detCap_rTensor_comp_detCup_lTensor :
    (detCap b).rTensor M ∘ₗ (TensorProduct.assoc R M M M).symm.toLinearMap ∘ₗ
        (detCup b).lTensor M =
      (TensorProduct.lid R M).symm.toLinearMap ∘ₗ (TensorProduct.rid R M).toLinearMap := by
  refine TensorProduct.ext (b.ext fun i ↦ LinearMap.ext_ring ?_)
  change (detCap b).rTensor M ((TensorProduct.assoc R M M M).symm (b i ⊗ₜ detCup b 1)) =
    (TensorProduct.lid R M).symm (TensorProduct.rid R M (b i ⊗ₜ (1 : R)))
  rw [detCup_one]
  fin_cases i <;> simp [TensorProduct.tmul_sub, TensorProduct.neg_tmul, detCap_tmul]

private theorem detCap_lTensor_comp_detCup_rTensor :
    (detCap b).lTensor M ∘ₗ (TensorProduct.assoc R M M M).toLinearMap ∘ₗ (detCup b).rTensor M =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap := by
  refine TensorProduct.ext (LinearMap.ext_ring (b.ext fun i ↦ ?_))
  change (detCap b).lTensor M (TensorProduct.assoc R M M M (detCup b 1 ⊗ₜ b i)) =
    (TensorProduct.rid R M).symm (TensorProduct.lid R M ((1 : R) ⊗ₜ b i))
  rw [detCup_one]
  fin_cases i <;> simp [TensorProduct.sub_tmul, TensorProduct.tmul_neg, detCap_tmul]

variable {b}

private theorem coact_tmul (i j : Fin 2) :
    Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b i ⊗ₜ b j) =
      ∑ k, ∑ l, (b k ⊗ₜ[R] b l) ⊗ₜ[R]
        (Comodule.coefficientMatrix (C := C) b k i *
          Comodule.coefficientMatrix (C := C) b l j) := by
  rw [Comodule.tensor_coact, Comodule.tensorCoact_tmul,
    Comodule.coact_basis_eq_sum_coefficientMatrix, Comodule.coact_basis_eq_sum_coefficientMatrix,
    TensorProduct.sum_tmul, map_sum]
  simp only [TensorProduct.tmul_sum, map_sum, Comodule.tensorCombine_tmul_tmul]

/-- The invariant vector, as a morphism of comodules from the trivial comodule. -/
private noncomputable def detCupHom (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    letI := Comodule.trivial (R := R) (C := C) (M := R)
    Comodule.Hom R C R (M ⊗[R] M) :=
  letI := Comodule.trivial (R := R) (C := C) (M := R)
  { detCup b with
    map_coact := by
      rw [Matrix.det_fin_two] at h
      refine LinearMap.ext_ring ?_
      have hr : TensorProduct.map (detCup b) LinearMap.id (1 ⊗ₜ[R] (1 : C)) =
          Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (detCup b 1) := by
        rw [TensorProduct.map_tmul, LinearMap.id_apply, detCup_one, map_sub, coact_tmul, coact_tmul,
          ← h]
        simp only [Fin.sum_univ_two, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        let c := Comodule.coefficientMatrix (C := C) b
        rw [mul_comm (c 0 1) (c 0 0), mul_comm (c 1 1) (c 1 0), mul_comm (c 1 1) (c 0 0),
          mul_comm (c 0 1) (c 1 0)]
        abel
      simpa [Comodule.trivial_coact_apply] using hr }

/-- The invariant form, as a morphism of comodules to the trivial comodule. -/
private noncomputable def detCapHom (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    letI := Comodule.trivial (R := R) (C := C) (M := R)
    Comodule.Hom R C (M ⊗[R] M) R :=
  letI := Comodule.trivial (R := R) (C := C) (M := R)
  { detCap b with
    map_coact := by
      rw [Matrix.det_fin_two] at h
      refine TensorProduct.ext (b.ext fun i ↦ b.ext fun j ↦ ?_)
      have hr : TensorProduct.map (detCap b) LinearMap.id
          (Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b i ⊗ₜ b j)) =
          detCap b (b i ⊗ₜ b j) ⊗ₜ[R] (1 : C) := by
        rw [coact_tmul]
        simp only [Fin.sum_univ_two, map_add, TensorProduct.map_tmul, detCap_tmul,
          LinearMap.id_apply, Basis.repr_self]
        fin_cases i <;> fin_cases j <;>
          simp [← TensorProduct.tmul_add, TensorProduct.neg_tmul, ← TensorProduct.tmul_neg, ← h] <;>
          ring_nf
      simpa [Comodule.trivial_coact_apply, detCap_tmul, TensorProduct.sub_tmul] using hr }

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

/-- The coevaluation of `detPairing`. -/
theorem detPairing_coevaluation_apply (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (r : R) :
    (detPairing h).coevaluation' r = r • (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) := by
  change detCup b r = _
  rw [← detCup_one, ← map_smul, smul_eq_mul, mul_one]

/-- The evaluation of `detPairing`. -/
theorem detPairing_evaluation_tmul (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (v w : M) :
    (detPairing h).evaluation' (v ⊗ₜ[R] w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 :=
  detCap_tmul b v w

/-- **The closed circle of a rank two comodule of determinant one is `-2`.** -/
theorem detPairing_circle (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    (detPairing h).coevaluation' ≫ (detPairing h).evaluation' =
      (-2 : R) • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} R C)) := by
  refine hom_ext_toLinearMap (LinearMap.ext_ring ?_)
  change detCap b (detCup b 1) = (-2 : R) • (1 : R)
  rw [detCup_one, map_sub, detCap_tmul, detCap_tmul]
  simp
  norm_num

end FGComoduleCat

namespace SpecialLinear

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule

/-- **The standard representation of `SL₂` is self-dual**, by the invariant vector
`e₁ ⊗ e₀ - e₀ ⊗ e₁` and the determinant form `v ⊗ w ↦ v₀ w₁ - v₁ w₀`. By
`TauCeti.FGComoduleCat.detPairing_circle` its closed circle is `-2`. -/
@[instance_reducible]
noncomputable def standardPairing :
    ExactPairing
      (FGComoduleCat.of (Fin 2 → R) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))
      (FGComoduleCat.of (Fin 2 → R)) :=
  FGComoduleCat.detPairing (det_coefficientMatrix_basisFun R 2)

/-- The closed circle of the standard representation of `SL₂` is `-2`. -/
theorem standardPairing_circle :
    (standardPairing R).coevaluation' ≫ (standardPairing R).evaluation' =
      (-2 : R) • 𝟙 (𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) :=
  FGComoduleCat.detPairing_circle _

end SpecialLinear

end TauCeti
