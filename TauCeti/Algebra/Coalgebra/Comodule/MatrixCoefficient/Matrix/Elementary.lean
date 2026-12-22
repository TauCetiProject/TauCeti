/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial
import TauCeti.LinearAlgebra.Basis.Coord

/-!
# Coefficient matrices of reindexed bases and of trivial comodules

The coefficient matrix `TauCeti.Comodule.coefficientMatrix b` of a comodule depends on a basis `b`.
This file computes it for a reindexed basis and for a trivial comodule.

## Main results

* `Module.Basis.coefficientMatrix_reindex`: reindexing the basis reindexes rows and columns.
* `Module.Basis.coefficientMatrix_trivial`: the coefficient matrix of a trivial comodule is the
  identity.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2, for comodules and their matrix coefficients.
-/

public section

open TauCeti TauCeti.Comodule

namespace Module.Basis

section Coalgebra

variable {R C M ι κ : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- Reindexing a basis reindexes the rows and columns of its coefficient matrix. -/
@[simp]
theorem coefficientMatrix_reindex [Comodule R C M] (b : Basis ι R M) (e : ι ≃ κ) :
    coefficientMatrix (C := C) (b.reindex e) =
      (coefficientMatrix (C := C) b).submatrix e.symm e.symm := by
  ext i j
  rw [Matrix.submatrix_apply, coefficientMatrix_apply, coefficientMatrix_apply,
    coord_reindex, reindex_apply]

end Coalgebra

section Bialgebra

variable {R C M ι : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
  [AddCommMonoid M] [Module R M]

/-- The coefficient matrix of a trivial comodule in any basis is the identity matrix. -/
theorem coefficientMatrix_trivial [DecidableEq ι] (b : Basis ι R M) :
    letI := Comodule.trivial (R := R) (C := C) (M := M)
    coefficientMatrix (C := C) b = 1 := by
  let _ := Comodule.trivial (R := R) (C := C) (M := M)
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_trivial, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul]

end Bialgebra

end Module.Basis
