/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution

/-!
# Odd involutions in size two are diagonalizable

Over a field `K` in which `2 ≠ 0`, an involution `M` of `K²` with determinant `-1` has
characteristic polynomial `X ^ 2 - 1`, whose roots `-1` and `1` are distinct. So `M` is conjugate
to `diag(-1, 1)`. This is the shape of the image of a complex conjugation under an odd
two-dimensional Galois representation in characteristic other than `2`.

## Main results

* `Matrix.exists_mul_eq_mul_diagonal_of_mul_self_eq_one_of_det_eq_neg_one_fin_two`: an involution
  of determinant `-1` in size two is conjugate to `diag(-1, 1)` when `2 ≠ 0`.
-/

public section

namespace Matrix

variable {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}

/-- **An involution of determinant `-1` in size two is conjugate to `diag(-1, 1)`** over a field
in which `2 ≠ 0`: there is an invertible `P` with `M * P = P * diag(-1, 1)`. Its columns are
eigenvectors of `M` for the eigenvalues `-1` and `1`. -/
theorem exists_mul_eq_mul_diagonal_of_mul_self_eq_one_of_det_eq_neg_one_fin_two
    (h2 : (2 : K) ≠ 0) (hM : M * M = 1) (hdet : M.det = -1) :
    ∃ P : GL (Fin 2) K,
      M * (P : Matrix (Fin 2) (Fin 2) K) = (P : Matrix (Fin 2) (Fin 2) K) * diagonal ![-1, 1] := by
  -- The eigenvalues `-1` and `1` are distinct roots of the characteristic polynomial `X ^ 2 - 1`.
  have hne : (-1 : K) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
  refine exists_mul_eq_mul_diagonal_of_isRoot_charpoly M (fun i j hij ↦ ?_) fun i ↦ ?_
  · fin_cases i <;> fin_cases j <;> simp_all [hne.symm]
  · rw [(charpoly_eq_X_sq_sub_one_iff_of_mul_self_eq_one_fin_two hM).2 hdet]
    fin_cases i <;> simp

end Matrix
