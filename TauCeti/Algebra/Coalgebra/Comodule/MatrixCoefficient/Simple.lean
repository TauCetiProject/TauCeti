/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Balanced
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Subcoalgebra
public import TauCeti.Algebra.Coalgebra.Subcomodule.Convolution

/-!
# The coefficient space of a simple comodule

Over an algebraically closed field, the matrix coefficient map of a finite-dimensional
simple comodule `M` identifies `M* ⊗ M` with its coefficient subcoalgebra. In particular,
that subcoalgebra has dimension `(dim M)²`, and the entries of the coefficient matrix of any
simple comodule in any basis are linearly independent
(`TauCeti.Comodule.linearIndependent_coefficientMatrix`).

The relations among the matrix coefficients of a simple comodule over any field are the
balancing relations `φ ⊗ f m - (φ ∘ f) ⊗ m` for its comodule endomorphisms `f`
(`TauCeti.Comodule.ker_matrixCoefficientTensor`). Over an algebraically closed field the
endomorphisms are scalars by Schur's lemma, so there are no relations
(`TauCeti.Comodule.balancingSubmodule_eq_bot`). No linear reductivity assumption on the coalgebra
is needed. For an affine group this identifies the individual blocks in the algebraic Peter--Weyl
decomposition, including in positive characteristic.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), §12, matrix coefficients.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section Finite

variable {k C M : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]
  [Module.Finite k M] [IsSimpleOrder (Subcomodule k C M)]

omit [Module.Finite k M] in
variable (k C M) in
/-- Over an algebraically closed field, a simple comodule has no balancing relations, since its
endomorphisms are scalars. -/
theorem balancingSubmodule_eq_bot : balancingSubmodule k C M = ⊥ := by
  rw [eq_bot_iff, balancingSubmodule_le_iff]
  intro f φ m
  obtain ⟨c, rfl⟩ := f.exists_eq_smul_id
  rw [Hom.smul_apply, Hom.smul_toLinearMap, Hom.id_toLinearMap, ← Hom.coe_toLinearMap,
    Hom.id_toLinearMap, LinearMap.id_apply, LinearMap.comp_smul, LinearMap.comp_id,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
  exact zero_mem _

omit [Module.Finite k M] in
/-- The matrix coefficient tensor map of a simple comodule over an algebraically closed field is
injective. -/
theorem matrixCoefficientTensor_injective :
    Function.Injective (matrixCoefficientTensor (R := k) (C := C) (M := M)) := by
  have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  have hmem : z ∈ balancingSubmodule k C M :=
    (ker_matrixCoefficientTensor isCompletelyReducible_of_isSimpleOrder).le hz
  rwa [balancingSubmodule_eq_bot, Submodule.mem_bot] at hmem

/-- The coefficient tensor identifies a simple comodule's tensor product `M* ⊗ M` with the
underlying module of its coefficient subcoalgebra. -/
noncomputable def matrixCoefficientTensorEquiv :
    Module.Dual k M ⊗[k] M ≃ₗ[k]
      (matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toSubmodule :=
  LinearEquiv.ofInjective (matrixCoefficientTensor (R := k) (C := C))
      matrixCoefficientTensor_injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [range_matrixCoefficientTensor, matrixCoefficientSubcoalgebra_toSubmodule])

/-- The coefficient-space identification is the coefficient tensor map on underlying vectors. -/
@[simp]
theorem coe_matrixCoefficientTensorEquiv_apply (z : Module.Dual k M ⊗[k] M) :
    (matrixCoefficientTensorEquiv (C := C) z : C) =
      matrixCoefficientTensor (C := C) z := by
  simp [matrixCoefficientTensorEquiv]

/-- The inverse coefficient-space identification recovers the tensor of a coefficient. -/
@[simp]
theorem matrixCoefficientTensor_matrixCoefficientTensorEquiv_symm
    (c : (matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toSubmodule) :
    matrixCoefficientTensor (C := C) ((matrixCoefficientTensorEquiv (C := C)).symm c) =
      (c : C) := by
  rw [← coe_matrixCoefficientTensorEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The coefficient subcoalgebra of a finite-dimensional simple comodule has square dimension
over an algebraically closed field. -/
theorem finrank_matrixCoefficientSubcoalgebra :
    Module.finrank k (matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toSubmodule =
      Module.finrank k M ^ 2 := by
  rw [← (matrixCoefficientTensorEquiv (k := k) (C := C) (M := M)).finrank_eq,
    Module.finrank_tensorProduct, Subspace.dual_finrank_eq, pow_two]

end Finite

/-- **Linear independence of the matrix coefficients of a simple comodule.** Over an algebraically
closed field, the entries of the coefficient matrix of any simple comodule in any basis are
linearly independent. -/
theorem linearIndependent_coefficientMatrix {k C M ι : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup M] [Module k M] [Comodule k C M] [IsSimpleOrder (Subcomodule k C M)]
    (b : Module.Basis ι k M) :
    LinearIndependent k (Function.uncurry (coefficientMatrix (C := C) b)) := by
  classical
  have : Module.Finite k M := Comodule.finite_of_isSimpleOrder (C := C)
  have : Finite ι := Module.Finite.finite_basis b
  have hcomp :
      ⇑(Finsupp.linearCombination k (Function.uncurry (coefficientMatrix (C := C) b))) =
        ⇑(matrixCoefficientTensor (R := k) (C := C) (M := M)) ∘
          ⇑(Finsupp.linearCombination k ⇑(b.dualBasis.tensorProduct b)) := by
    ext l
    simp only [Function.comp_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    refine Finsupp.sum_congr fun ⟨i, j⟩ _ ↦ ?_
    simp [Function.uncurry, coefficientMatrix_apply, Module.Basis.tensorProduct_apply,
      b.coe_dualBasis]
  rw [LinearIndependent, hcomp]
  exact matrixCoefficientTensor_injective.comp (b.dualBasis.tensorProduct b).linearIndependent

end TauCeti.Comodule
