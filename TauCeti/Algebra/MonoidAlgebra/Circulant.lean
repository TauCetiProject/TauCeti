/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Circulant matrices and the group algebra

Let `R` be a commutative semiring and `G` a finite additive group. Mathlib's
`Algebra.leftMulMatrix (AddMonoidAlgebra.basis G R)` is the injective homomorphism of `R`-algebras
from the group algebra `R[G]` (Mathlib's `AddMonoidAlgebra R G`) to `Matrix G G R` that sends `x`
to the matrix of left multiplication by `x` in the basis `single g 1`. This file proves that this
matrix is the circulant matrix `circulant x.coeff` of the coefficients of `x`, and that the range
of the homomorphism is the set of circulant matrices. For `G = ZMod N` and `R = ℂ` these are the
`N × N` circulant matrices.

## Main statements

* `AddMonoidAlgebra.leftMulMatrix_basis_eq_circulant`: the matrix of left multiplication by `x`
  in the basis `single g 1` is `circulant x.coeff`.
* `AddMonoidAlgebra.leftMulMatrix_basis_single`: the matrix of left multiplication by
  `single a r` is `circulant (Pi.single a r)`.
* `AddMonoidAlgebra.range_leftMulMatrix_basis`: the range of this homomorphism is the set of
  circulant matrices.
* `Matrix.exists_algHom_circulant`: there is an injective `R`-algebra homomorphism from `R[G]` to
  `Matrix G G R` that sends each element to the circulant matrix of its coefficients.
-/

public section

open Matrix

variable {R G : Type*} [CommSemiring R] [AddGroup G] [Fintype G] [DecidableEq G]

namespace AddMonoidAlgebra

/-- The matrix of left multiplication by `x` in the basis `single g 1` of the group algebra
`R[G]` is the circulant matrix of the coefficients of `x`. -/
@[simp]
theorem leftMulMatrix_basis_eq_circulant (x : AddMonoidAlgebra R G) :
    Algebra.leftMulMatrix (AddMonoidAlgebra.basis G R) x = circulant x.coeff := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, circulant_apply, sub_eq_add_neg]

/-- The matrix of left multiplication by `single a r` in the basis `single g 1` of the group
algebra `R[G]` is `circulant (Pi.single a r)`, the matrix that sends the basis vector at `j` to `r`
times the basis vector at `a + j`. -/
theorem leftMulMatrix_basis_single (a : G) (r : R) :
    Algebra.leftMulMatrix (AddMonoidAlgebra.basis G R) (single a r) =
      circulant (Pi.single a r) := by
  simp [Finsupp.single_eq_pi_single]

/-- The range of the left regular representation `R[G] →ₐ[R] Matrix G G R` in the basis
`single g 1` is the set of circulant matrices. -/
theorem range_leftMulMatrix_basis :
    Set.range (Algebra.leftMulMatrix (AddMonoidAlgebra.basis G R)) =
      Set.range (circulant : (G → R) → Matrix G G R) := by
  ext M
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.coeff, (leftMulMatrix_basis_eq_circulant x).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm v), ?_⟩
    rw [leftMulMatrix_basis_eq_circulant, coeff_ofCoeff, Finsupp.coe_equivFunOnFinite_symm]

end AddMonoidAlgebra

namespace Matrix

variable (R G) in
/-- There is an injective homomorphism of `R`-algebras from the group algebra `R[G]` to the
matrices indexed by `G` that sends each element to the circulant matrix of its coefficients. -/
theorem exists_algHom_circulant :
    ∃ φ : AddMonoidAlgebra R G →ₐ[R] Matrix G G R,
      Function.Injective φ ∧ ∀ a, φ a = circulant a.coeff :=
  ⟨Algebra.leftMulMatrix (AddMonoidAlgebra.basis G R), Algebra.leftMulMatrix_injective _,
    AddMonoidAlgebra.leftMulMatrix_basis_eq_circulant⟩

end Matrix
