/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.JacobiSOR.MMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.MMatrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Comparison

/-!
# Splittings of an M-matrix by deleting off-diagonal entries

Let `A` be a real square matrix with nonpositive off-diagonal entries which is invertible with
entrywise nonnegative inverse (a nonsingular M-matrix). This file proves that every matrix `M`
with nonpositive off-diagonal entries which dominates `A` entrywise, `A i j ≤ M i j`, is again a
nonsingular M-matrix, and that the splitting `A = M - (M - A)` is then regular, so that the
spectral radius of its iteration matrix `M⁻¹ * (M - A)` over `ℂ` is less than one.

The matrices `M` obtained from `A` by replacing some off-diagonal entries by zero are of this
form. They include the diagonal part of `A` (the Jacobi splitting), its lower triangular part
(the Gauss–Seidel splitting), and the block diagonal and block lower triangular parts of `A` for
any partition of the indices (the block Jacobi and block Gauss–Seidel splittings).

The proof compares Jacobi matrices. The diagonal of `A` is positive by
`Matrix.diag_pos_of_inv_nonneg`, and so is that of `M`. A matrix with positive diagonal and
nonpositive off-diagonal entries is a nonsingular M-matrix if and only if its Jacobi matrix has
spectral radius less than one (`Matrix.spectralRadius_map_jacobiMatrix_lt_one_iff`), and the
Jacobi matrix of `M` is entrywise between `0` and that of `A`, so its spectral radius is not
larger, by the monotonicity of the spectral radius of nonnegative matrices.

The hypothesis on the off-diagonal entries of `M` cannot be dropped: `A = [[1, 0], [0, 1]]` is a
nonsingular M-matrix and `M = [[1, 1], [1, 1]] ≥ A` is singular.

## Main results

* `Matrix.isUnit_and_inv_nonneg_of_le`: a matrix with nonpositive off-diagonal entries which
  dominates a nonsingular M-matrix entrywise is a nonsingular M-matrix.
* `Matrix.spectralRadius_inv_mul_sub_lt_one_of_le`: for such `M`, the iteration matrix
  `M⁻¹ * (M - A)` has spectral radius less than one.
* `Matrix.spectralRadius_inv_mul_lt_one_of_offDiag_zero`: the splitting obtained by deleting
  off-diagonal entries of a nonsingular M-matrix is regular and convergent.

## References

* R. S. Varga, *Matrix Iterative Analysis*, second edition, Springer Series in Computational
  Mathematics 27, 2000: Theorem 3.25, p. 91, and Theorem 3.29, p. 96.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 1.33, p. 31.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}

/-- A real matrix `M` with nonpositive off-diagonal entries which dominates entrywise an
invertible matrix `A` with entrywise nonnegative inverse is itself invertible with entrywise
nonnegative inverse: a Z-matrix above a nonsingular M-matrix is a nonsingular M-matrix. -/
theorem isUnit_and_inv_nonneg_of_le (hA : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j)
    (hAM : ∀ i j, A i j ≤ M i j) (hM : ∀ i j, i ≠ j → M i j ≤ 0) :
    IsUnit M ∧ ∀ i j, 0 ≤ M⁻¹ i j := by
  have hZ (i j : ι) (hij : i ≠ j) : A i j ≤ 0 := (hAM i j).trans (hM i j hij)
  have hd := diag_pos_of_inv_nonneg hZ hA hAinv
  have hdM (i : ι) : 0 < M i i := (hd i).trans_le (hAM i i)
  exact (spectralRadius_map_jacobiMatrix_lt_one_iff hdM hM).1
    ((spectralRadius_le_spectralRadius_of_nonneg_of_le (jacobiMatrix_nonneg hdM hM)
      (jacobiMatrix_le_jacobiMatrix hd hAM hM)).trans_lt
      ((spectralRadius_map_jacobiMatrix_lt_one_iff hd hZ).2 ⟨hA, hAinv⟩))

/-- If a real matrix `M` with nonpositive off-diagonal entries dominates entrywise an invertible
matrix `A` with entrywise nonnegative inverse, then the iteration matrix `M⁻¹ * (M - A)` of the
regular splitting `A = M - (M - A)` has spectral radius less than one. -/
theorem spectralRadius_inv_mul_sub_lt_one_of_le (hA : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j)
    (hAM : ∀ i j, A i j ≤ M i j) (hM : ∀ i j, i ≠ j → M i j ≤ 0) :
    spectralRadius ℂ ((M⁻¹ * (M - A)).map ((↑) : ℝ → ℂ)) < 1 := by
  obtain ⟨hMu, hMinv⟩ := isUnit_and_inv_nonneg_of_le hA hAinv hAM hM
  exact (spectralRadius_inv_mul_lt_one_iff (sub_sub_cancel M A).symm hMu hMinv
    fun i j ↦ sub_nonneg.2 (hAM i j)).2 ⟨hA, hAinv⟩

/-- **Splittings by deleting off-diagonal entries.** Let `A` have nonpositive off-diagonal
entries and be invertible with entrywise nonnegative inverse, and let `M` agree with `A` on the
diagonal and, off the diagonal, either agree with `A` or vanish. Then `M` is invertible with
entrywise nonnegative inverse, `M - A` is entrywise nonnegative, so that `A = M - (M - A)` is a
regular splitting, and the spectral radius of `M⁻¹ * (M - A)` is less than one. -/
theorem spectralRadius_inv_mul_lt_one_of_offDiag_zero (hZ : ∀ i j, i ≠ j → A i j ≤ 0)
    (hA : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) (hdiag : ∀ i, M i i = A i i)
    (hoff : ∀ i j, i ≠ j → M i j = A i j ∨ M i j = 0) :
    IsUnit M ∧ (∀ i j, 0 ≤ M⁻¹ i j) ∧ (∀ i j, 0 ≤ (M - A) i j) ∧
      spectralRadius ℂ ((M⁻¹ * (M - A)).map ((↑) : ℝ → ℂ)) < 1 := by
  have hAM (i j : ι) : A i j ≤ M i j := by
    rcases eq_or_ne i j with rfl | hij
    · exact (hdiag i).ge
    · rcases hoff i j hij with h | h
      · exact h.ge
      · exact h ▸ hZ i j hij
  have hM (i j : ι) (hij : i ≠ j) : M i j ≤ 0 := by
    rcases hoff i j hij with h | h
    · exact h ▸ hZ i j hij
    · exact h.le
  obtain ⟨hMu, hMinv⟩ := isUnit_and_inv_nonneg_of_le hA hAinv hAM hM
  exact ⟨hMu, hMinv, fun i j ↦ sub_nonneg.2 (hAM i j),
    spectralRadius_inv_mul_sub_lt_one_of_le hA hAinv hAM hM⟩

end Matrix
