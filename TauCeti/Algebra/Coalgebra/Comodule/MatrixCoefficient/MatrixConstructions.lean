/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product

/-!
# Coefficient matrices of reindexed bases, trivial comodules and tensor products

The coefficient matrix `TauCeti.Comodule.coefficientMatrix b` of a comodule depends on a basis `b`.
This file computes it for a reindexed basis, for a trivial comodule and for the product basis of a
tensor product of comodules.

## Main results

* `TauCeti.Comodule.coefficientMatrix_reindex`: reindexing the basis reindexes rows and columns.
* `TauCeti.Comodule.coefficientMatrix_trivial`: the coefficient matrix of a trivial comodule is the
  identity.
* `TauCeti.Comodule.coefficientMatrix_tensorProduct`: the coefficient matrix of a tensor product is
  the Kronecker product of the two coefficient matrices.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2, for the coefficients of a tensor product of
  comodules.
-/

public section

open Module
open scoped Kronecker TensorProduct

namespace TauCeti.Comodule

section Coalgebra

variable {R C M ι κ : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- Reindexing a basis reindexes the rows and columns of its coefficient matrix. -/
@[simp]
theorem coefficientMatrix_reindex [Comodule R C M] (b : Basis ι R M) (e : ι ≃ κ) :
    coefficientMatrix (C := C) (b.reindex e) =
      (coefficientMatrix (C := C) b).submatrix e.symm e.symm := by
  ext i j
  have h : (b.reindex e).coord i = b.coord (e.symm i) := by
    ext m
    simp
  rw [Matrix.submatrix_apply, coefficientMatrix_apply, coefficientMatrix_apply, h,
    Basis.reindex_apply]

end Coalgebra

section Bialgebra

variable {R C M N ι κ : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The coefficient matrix of a trivial comodule in any basis is the identity matrix. -/
theorem coefficientMatrix_trivial [DecidableEq ι] (b : Basis ι R M) :
    letI := trivial (R := R) (C := C) (M := M)
    coefficientMatrix (C := C) b = 1 := by
  let _ := trivial (R := R) (C := C) (M := M)
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_trivial, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul]

/-- The coefficient matrix of a tensor product of comodules, in the product of two bases, is the
Kronecker product of the two coefficient matrices, in this order. -/
theorem coefficientMatrix_tensorProduct [Comodule R C M] [Comodule R C N]
    (b : Basis ι R M) (c : Basis κ R N) :
    letI := tensor R C M N
    coefficientMatrix (C := C) (b.tensorProduct c) =
      coefficientMatrix (C := C) b ⊗ₖ coefficientMatrix (C := C) c := by
  let _ := tensor R C M N
  ext ⟨i, i'⟩ j
  have h : (b.tensorProduct c).coord (i, i') =
      TensorProduct.dualDistrib R M N (b.coord i ⊗ₜ[R] c.coord i') := by
    ext m n
    simp [mul_comm]
  rw [Matrix.kronecker_apply, coefficientMatrix_apply, coefficientMatrix_apply,
    coefficientMatrix_apply, h,
    Basis.tensorProduct_apply', matrixCoefficient_tensor]

end Bialgebra

end TauCeti.Comodule
