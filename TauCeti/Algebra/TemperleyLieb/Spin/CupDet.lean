/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# A matrix multiplies the cup at `q = 1` by its determinant

At `q = 1` the cup of the spin model of the Temperley–Lieb algebras is the standard alternating
tensor of `R²`. So a `2 × 2` matrix `g` acting on both factors multiplies it by `det g`. This is
`TauCeti.TemperleyLieb.mul_spinCup_one_mul_transpose` as an equation of matrices, and
`TauCeti.TemperleyLieb.sum_mul_mul_spinCup_one` for the entries.
-/

public section

open Matrix

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R]

/-- The cup at `q = 1` is the standard alternating matrix, with `true` as the first index. -/
private theorem of_spinCup_one : (Matrix.of (spinCup (1 : Rˣ)) : Matrix Bool Bool R) =
    (J PUnit.{1} R).submatrix (Equiv.boolEquivPUnitSumPUnit.trans (Equiv.sumComm _ _))
      (Equiv.boolEquivPUnitSumPUnit.trans (Equiv.sumComm _ _)) := by
  ext a b
  cases a <;> cases b <;> simp [J, Equiv.boolEquivPUnitSumPUnit]

/-- The law `g * J * gᵀ = det g • J` for a matrix whose indices are read as `PUnit ⊕ PUnit`. -/
private theorem mul_J_submatrix_mul_transpose (e : Bool ≃ PUnit.{1} ⊕ PUnit.{1})
    (g : Matrix Bool Bool R) :
    g * (J PUnit R).submatrix e e * gᵀ = g.det • (J PUnit R).submatrix e e := by
  have h := transpose_mul_J_mul_eq_det_smul (gᵀ.submatrix e.symm e.symm)
  rw [transpose_submatrix, transpose_transpose, det_submatrix_equiv_self, det_transpose] at h
  have h' := congrArg (fun M ↦ M.submatrix e e) h
  simpa only [← submatrix_mul_equiv _ _ e e e, submatrix_submatrix, Equiv.symm_comp_self,
    submatrix_id_id, submatrix_smul, Pi.smul_apply] using h'

/-- At `q = 1`, a matrix acting on both factors multiplies the cup by its determinant. -/
theorem mul_spinCup_one_mul_transpose (g : Matrix Bool Bool R) :
    g * Matrix.of (spinCup 1) * gᵀ = g.det • Matrix.of (spinCup 1) := by
  rw [of_spinCup_one, mul_J_submatrix_mul_transpose]

/-- At `q = 1`, a matrix acting on both factors multiplies the entries of the cup by its
determinant. -/
theorem sum_mul_mul_spinCup_one (g : Matrix Bool Bool R) (a b : Bool) :
    ∑ p : Bool × Bool, g a p.1 * g b p.2 * spinCup 1 p.1 p.2 = g.det * spinCup 1 a b := by
  have h := congrFun₂ (mul_spinCup_one_mul_transpose g) a b
  rw [mul_mul_apply_eq_sum_kronecker_transpose] at h
  simpa only [transpose_transpose, kroneckerMap_apply, of_apply, Matrix.smul_apply,
    smul_eq_mul] using h

end TauCeti.TemperleyLieb
