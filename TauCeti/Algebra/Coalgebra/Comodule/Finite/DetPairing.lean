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
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.LinearAlgebra.Determinant.FinTwoPairing
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The self-duality of a rank two comodule of determinant one

Let `M` be a comodule over a commutative bialgebra which is free of rank two, with a basis
`(b₀, b₁)` whose coefficient matrix has determinant one. The vector `b₁ ⊗ b₀ - b₀ ⊗ b₁` is invariant
and the form `(v, w) ↦ v₀ w₁ - v₁ w₀` is equivariant. They satisfy the zigzag equations, so `M` is
its own dual in the category of finitely generated comodules, and the closed circle, the form
evaluated at the vector, is `-2`. The linear maps and the zigzag equations are in
`TauCeti.LinearAlgebra.Determinant.FinTwoPairing`.

The standard representation of `SL₂` is the main example, in
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing`.

## Main definitions

* `TauCeti.FGComoduleCat.detPairing`: the self-duality of a rank two comodule of determinant one.

## Main results

* `TauCeti.FGComoduleCat.detPairing_coevaluation_toLinearMap`,
  `TauCeti.FGComoduleCat.detPairing_evaluation_toLinearMap`: the underlying linear maps of its
  coevaluation and its evaluation are `Module.Basis.detCup` and `Module.Basis.detCap`.
* `TauCeti.FGComoduleCat.detPairing_coevaluation_apply`,
  `TauCeti.FGComoduleCat.detPairing_evaluation_tmul`: its coevaluation and its evaluation.
* `TauCeti.FGComoduleCat.detPairing_circle`: its closed circle is `-2`.
* `TauCeti.FGComoduleCat.detPairing_evaluation_surjective`: its evaluation is surjective.
* `TauCeti.FGComoduleCat.braiding_hom_eq_id_add_detPairing`: the flip of `M ⊗ M` is the identity
  plus the evaluation followed by the coevaluation.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
* The construction of the `ExactPairing` from the linear maps follows
  `TauCeti.FGComoduleCat.instExactPairingDual` in
  `TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid`, the pairing with the dual comodule.
-/

public section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace TauCeti

universe u v

namespace FGComoduleCat

attribute [local instance] Comodule.tensor

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [Bialgebra R C]
  {M : Type u} [AddCommGroup M] [Module R M] [Comodule R C M] {b : Basis (Fin 2) R M}

/-- The vector `b₁ ⊗ b₀ - b₀ ⊗ b₁` is invariant. -/
private theorem coact_detCup_one (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) =
      (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) ⊗ₜ[R] (1 : C) := by
  -- The transposed coefficient matrix scales the area form by its determinant.
  have key (k l : Fin 2) :
      Comodule.coefficientMatrix (C := C) b k 1 * Comodule.coefficientMatrix (C := C) b l 0 -
        Comodule.coefficientMatrix (C := C) b k 0 * Comodule.coefficientMatrix (C := C) b l 1 =
      (Pi.single l 1 : Fin 2 → C) 0 * (Pi.single k 1 : Fin 2 → C) 1 -
        (Pi.single l 1 : Fin 2 → C) 1 * (Pi.single k 1 : Fin 2 → C) 0 := by
    have := Matrix.mulVec_area_fin_two (Comodule.coefficientMatrix (C := C) b).transpose
      (Pi.single l 1) (Pi.single k 1)
    rw [Matrix.det_transpose, h, one_mul] at this
    rw [← this]
    simp [mul_comm]
  rw [map_sub, b.tensor_coact_basis_tmul_basis b, b.tensor_coact_basis_tmul_basis b]
  simp only [← Finset.sum_sub_distrib, ← TensorProduct.tmul_sub, key]
  simp [Fin.sum_univ_two, TensorProduct.add_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    sub_eq_add_neg, add_comm]

/-- The form `v ⊗ w ↦ v₀ w₁ - v₁ w₀` is invariant. -/
private theorem map_detCap_coact (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (i j : Fin 2) :
    TensorProduct.map b.detCap LinearMap.id
        (Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b i ⊗ₜ b j)) =
      b.detCap (b i ⊗ₜ b j) ⊗ₜ[R] (1 : C) := by
  -- The coefficient matrix scales the area form by its determinant.
  have key := Matrix.mulVec_area_fin_two (Comodule.coefficientMatrix (C := C) b)
    (Pi.single i 1) (Pi.single j 1)
  rw [h, one_mul] at key
  refine (TensorProduct.lid R C).injective ?_
  rw [b.tensor_coact_basis_tmul_basis b]
  have e : (algebraMap R C) (b.detCap (b i ⊗ₜ b j)) =
      (Pi.single i 1 : Fin 2 → C) 0 * (Pi.single j 1 : Fin 2 → C) 1 -
        (Pi.single i 1 : Fin 2 → C) 1 * (Pi.single j 1 : Fin 2 → C) 0 := by
    fin_cases i <;> fin_cases j <;> simp
  rw [TensorProduct.lid_tmul, ← Algebra.algebraMap_eq_smul_one, e, ← key]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- The invariant vector, as a morphism of comodules from the trivial comodule. -/
private noncomputable def detCupHom (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    letI := Comodule.trivial (R := R) (C := C) (M := R)
    Comodule.Hom R C R (M ⊗[R] M) :=
  letI := Comodule.trivial (R := R) (C := C) (M := R)
  { b.detCup with
    map_coact := LinearMap.ext_ring <| by
      simpa [Comodule.trivial_coact_apply, Basis.detCup_apply] using (coact_detCup_one h).symm }

/-- The invariant form, as a morphism of comodules to the trivial comodule. -/
private noncomputable def detCapHom (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    letI := Comodule.trivial (R := R) (C := C) (M := R)
    Comodule.Hom R C (M ⊗[R] M) R :=
  letI := Comodule.trivial (R := R) (C := C) (M := R)
  { b.detCap with
    map_coact := TensorProduct.ext <| b.ext fun i ↦ b.ext fun j ↦ by
      simpa [Comodule.trivial_coact_apply, Basis.detCap_tmul, TensorProduct.sub_tmul] using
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
    exact b.detCap_rTensor_comp_detCup_lTensor
  evaluation_coevaluation' := by
    refine hom_ext_toLinearMap ?_
    rw [← id_tensorHom, ← tensorHom_id]
    simp only [toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
      associator_hom_toLinearMap, leftUnitor_hom_toLinearMap, rightUnitor_inv_toLinearMap,
      LinearMap.comp_assoc]
    exact b.detCap_lTensor_comp_detCup_rTensor

-- The morphisms in `detPairing` are the maps `b.detCup` and `b.detCap`, wrapped as morphisms of
-- finitely generated comodules. So the next two equations hold by definition.

/-- The underlying linear map of the coevaluation of `detPairing` is `Module.Basis.detCup`. -/
@[simp]
theorem detPairing_coevaluation_toLinearMap
    (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    (@ExactPairing.coevaluation _ _ _ _ _ (detPairing h)).hom.toLinearMap = b.detCup := (rfl)

/-- The underlying linear map of the evaluation of `detPairing` is `Module.Basis.detCap`. -/
@[simp]
theorem detPairing_evaluation_toLinearMap
    (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    (@ExactPairing.evaluation _ _ _ _ _ (detPairing h)).hom.toLinearMap = b.detCap := (rfl)

/-- The coevaluation of `detPairing`. -/
@[simp]
theorem detPairing_coevaluation_apply (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (r : R) :
    @ExactPairing.coevaluation _ _ _ _ _ (detPairing h) r = r • (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) :=
  -- Applying a morphism is applying its underlying linear map, by `hom_toLinearMap_apply`.
  (LinearMap.congr_fun (detPairing_coevaluation_toLinearMap h) r).trans (b.detCup_apply r)

/-- The evaluation of `detPairing`. -/
@[simp]
theorem detPairing_evaluation_tmul (h : (Comodule.coefficientMatrix (C := C) b).det = 1)
    (v w : M) :
    @ExactPairing.evaluation _ _ _ _ _ (detPairing h) (v ⊗ₜ[R] w) =
      b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 :=
  -- As for the coevaluation, by `hom_toLinearMap_apply`.
  (LinearMap.congr_fun (detPairing_evaluation_toLinearMap h) (v ⊗ₜ[R] w)).trans
    (b.detCap_tmul v w)

/-- **The closed circle of a rank two comodule of determinant one is `-2`.** -/
@[simp]
theorem detPairing_circle (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    @ExactPairing.coevaluation _ _ _ _ _ (detPairing h) ≫
        @ExactPairing.evaluation _ _ _ _ _ (detPairing h) =
      (-2 : R) • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} R C)) := by
  refine hom_ext_toLinearMap ?_
  rw [toLinearMap_comp, detPairing_evaluation_toLinearMap, detPairing_coevaluation_toLinearMap,
    hom_smul, ComoduleCat.toLinearMap_smul, toLinearMap_id]
  exact b.detCap_comp_detCup

/-- The evaluation of `detPairing` is surjective. -/
theorem detPairing_evaluation_surjective (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    Function.Surjective (@ExactPairing.evaluation _ _ _ _ _ (detPairing h)) := fun c ↦
  ⟨b 0 ⊗ₜ[R] (c • b 1), (detPairing_evaluation_tmul h _ _).trans <| by simp⟩

/-- **The flip of `M ⊗ M`, for a rank two comodule `M` of determinant one**, is the identity plus
the evaluation of `detPairing` followed by its coevaluation. -/
theorem braiding_hom_eq_id_add_detPairing
    (h : (Comodule.coefficientMatrix (C := C) b).det = 1) :
    (β_ (of (R := R) (C := C) M : FGComoduleCat.{u, v, u} R C) (of (R := R) (C := C) M)).hom =
      𝟙 _ + @ExactPairing.evaluation _ _ _ _ _ (detPairing h) ≫
        @ExactPairing.coevaluation _ _ _ _ _ (detPairing h) := by
  refine hom_ext_toLinearMap ?_
  rw [hom_add, ComoduleCat.toLinearMap_add, toLinearMap_id, toLinearMap_comp,
    detPairing_coevaluation_toLinearMap, detPairing_evaluation_toLinearMap]
  -- The underlying map of the braiding is `TensorProduct.comm`, by `braiding_hom_apply`.
  exact (TensorProduct.ext' fun v w ↦ braiding_hom_apply v w).trans
    b.comm_eq_id_add_detCup_comp_detCap

end FGComoduleCat

end TauCeti
