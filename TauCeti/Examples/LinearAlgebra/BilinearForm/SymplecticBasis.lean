/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Unimodular

/-!
# Integral symplectic bases: a nondegenerate form without one

The alternating form on `ℤ²` with matrix `[[0, 2], [-2, 0]]` has determinant `4`. It is
nondegenerate, but its Gram determinant is not `1`, so it is not a perfect pairing and no basis of
`ℤ²` puts it in the standard symplectic form `Matrix.J`. Over `ℤ` it is unimodularity, not
nondegeneracy, that gives a symplectic basis.
-/

public section

open Matrix Module LinearMap

namespace TauCeti.SymplecticBasisExamples

/-- The matrix `[[0, 2], [-2, 0]]`. -/
abbrev twiceJ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 2; -2, 0]

/-- The form of `twiceJ` is alternating. -/
theorem isAlt_twiceJ : (Matrix.toBilin' twiceJ).IsAlt := fun x ↦ by
  simp [Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- The determinant of `twiceJ` is `4`. -/
theorem det_twiceJ : twiceJ.det = 4 := by
  simp [det_fin_two]

/-- The form of `twiceJ` is nondegenerate. -/
theorem nondegenerate_twiceJ : (Matrix.toBilin' twiceJ).Nondegenerate :=
  BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by rw [det_twiceJ]; decide)

/-- The form of `twiceJ` is not a perfect pairing: its Gram determinant is `4`, not `1`. -/
theorem not_isPerfPair_twiceJ : ¬(Matrix.toBilin' twiceJ).IsPerfPair := by
  rw [isAlt_twiceJ.isPerfPair_iff_det_toMatrix_eq_one (Pi.basisFun ℤ (Fin 2)),
    BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin', det_twiceJ]
  decide

/-- No basis of `ℤ²` puts the form of `twiceJ` in the standard symplectic form. -/
theorem not_exists_basis_toMatrix_eq_J_twiceJ :
    ¬∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) ℤ (Fin 2 → ℤ)),
      BilinForm.toMatrix b (Matrix.toBilin' twiceJ) = Matrix.J (Fin m) ℤ := by
  rw [← isAlt_twiceJ.isPerfPair_iff_exists_basis_toMatrix_eq_J]
  exact not_isPerfPair_twiceJ

end TauCeti.SymplecticBasisExamples
