/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner
import Mathlib.LinearAlgebra.Determinant

/-!
# Change of basis for comodule coefficient matrices

The coefficient matrices of a finite free comodule intertwine with the scalar extension of
the change-of-basis matrix. This turns a triangular comodule basis into a conjugation of
the corresponding matrix-valued point.

It follows that the determinant of the coefficient matrix does not depend on the basis
(`Module.Basis.det_coefficientMatrix_eq`).
-/

public section

open Module TauCeti TauCeti.Comodule
open scoped TensorProduct

namespace Module.Basis

variable {R C M ι κ : Type*} [CommSemiring R] [Semiring C] [Algebra R C]
variable [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [Fintype ι] [Fintype κ]

/-- Coefficient matrices intertwine with the change-of-basis matrix, extended to the
coefficient algebra. The bases may have different finite index types. -/
theorem coefficientMatrix_mul_toMatrix (b : Basis ι R M) (c : Basis κ R M) :
    coefficientMatrix (C := C) b * (b.toMatrix c).map (algebraMap R C) =
      (b.toMatrix c).map (algebraMap R C) * coefficientMatrix (C := C) c := by
  classical
  simpa [← LinearMap.toMatrix_id_eq_basis_toMatrix] using
    (Hom.id R C M).coefficientMatrix_mul_toMatrix c b

/-- The determinant of the coefficient matrix does not depend on the basis. -/
theorem det_coefficientMatrix_eq {R C M ι κ : Type*} [CommRing R] [CommRing C] [Algebra R C]
    [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (b : Basis ι R M) (c : Basis κ R M) :
    (coefficientMatrix (C := C) b).det = (coefficientMatrix (C := C) c).det := by
  cases subsingleton_or_nontrivial C
  · exact Subsingleton.elim _ _
  have := (algebraMap R C).domain_nontrivial
  let c' := c.reindex (b.indexEquiv c).symm
  have hc : (coefficientMatrix (C := C) c').det = (coefficientMatrix (C := C) c).det := by
    simp [c', coefficientMatrix_reindex]
  have h := congrArg Matrix.det (b.coefficientMatrix_mul_toMatrix (C := C) c')
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h
  rw [← hc]
  refine IsUnit.mul_left_cancel ?_ h
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (b.isUnit_det c').map _

end Module.Basis
