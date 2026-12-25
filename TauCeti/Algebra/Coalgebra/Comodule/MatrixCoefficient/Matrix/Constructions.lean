/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Coefficient matrices of tensor products of comodules

The coefficient matrix of a tensor product of comodules, in the product of two bases, is the
Kronecker product of the two coefficient matrices (`Module.Basis.coefficientMatrix_tensorProduct`).

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2, for the coefficients of a tensor product of
  comodules.
-/

public section

open TauCeti TauCeti.Comodule
open scoped Kronecker TensorProduct

namespace Module.Basis

variable {R C M N ι κ : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The coefficient matrix of a tensor product of comodules, in the product of two bases, is the
Kronecker product of the two coefficient matrices, in this order. -/
@[simp]
theorem coefficientMatrix_tensorProduct [Comodule R C M] [Comodule R C N]
    (b : Basis ι R M) (c : Basis κ R N) :
    letI := Comodule.tensor R C M N
    coefficientMatrix (C := C) (b.tensorProduct c) =
      coefficientMatrix (C := C) b ⊗ₖ coefficientMatrix (C := C) c := by
  let _ := Comodule.tensor R C M N
  ext ⟨i, i'⟩ j
  rw [Matrix.kronecker_apply, coefficientMatrix_apply, coefficientMatrix_apply,
    coefficientMatrix_apply, coord_tensorProduct, tensorProduct_apply', matrixCoefficient_tensor]

end Module.Basis
