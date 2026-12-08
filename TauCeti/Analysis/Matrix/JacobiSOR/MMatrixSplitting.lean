/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.JacobiSOR.MMatrix
import TauCeti.LinearAlgebra.Matrix.Diagonal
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

* `Matrix.spectralRadius_map_jacobiMatrix_lt_one_iff`: a real matrix with positive diagonal and
  nonpositive off-diagonal entries is invertible with entrywise nonnegative inverse if and only
  if its Jacobi matrix has spectral radius less than one.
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

section OrderedField

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {A M : Matrix ι ι K}

/-- The Jacobi matrix of a matrix with positive diagonal and nonpositive off-diagonal entries is
entrywise nonnegative. -/
theorem jacobiMatrix_nonneg (hd : ∀ i, 0 < M i i) (hM : ∀ i j, i ≠ j → M i j ≤ 0) (i j : ι) :
    0 ≤ jacobiMatrix M i j := by
  rw [jacobiMatrix_apply (fun i ↦ (hd i).ne'.isUnit), Ring.inverse_eq_inv']
  rcases eq_or_ne i j with rfl | hij
  · rw [one_apply_eq, inv_mul_cancel₀ (hd i).ne', sub_self]
  · rw [one_apply_ne hij, zero_sub, ← mul_neg]
    exact mul_nonneg (inv_nonneg.2 (hd i).le) (neg_nonneg.2 (hM i j hij))

/-- If `M` dominates `A` entrywise, `A` has positive diagonal and `M` has nonpositive off-diagonal
entries, then the Jacobi matrix of `M` is entrywise at most that of `A`. -/
theorem jacobiMatrix_le_jacobiMatrix (hd : ∀ i, 0 < A i i) (hAM : ∀ i j, A i j ≤ M i j)
    (hM : ∀ i j, i ≠ j → M i j ≤ 0) (i j : ι) : jacobiMatrix M i j ≤ jacobiMatrix A i j := by
  have hdM (i : ι) : 0 < M i i := (hd i).trans_le (hAM i i)
  rw [jacobiMatrix_apply (fun i ↦ (hdM i).ne'.isUnit),
    jacobiMatrix_apply (fun i ↦ (hd i).ne'.isUnit), Ring.inverse_eq_inv']
  rcases eq_or_ne i j with rfl | hij
  · rw [one_apply_eq, inv_mul_cancel₀ (hdM i).ne', inv_mul_cancel₀ (hd i).ne']
  · rw [one_apply_ne hij, zero_sub, zero_sub, ← mul_neg, ← mul_neg]
    exact mul_le_mul (inv_anti₀ (hd i) (hAM i i)) (neg_le_neg (hAM i j))
      (neg_nonneg.2 (hM i j hij)) (inv_nonneg.2 (hd i).le)

end OrderedField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}

/-- A real matrix with positive diagonal and nonpositive off-diagonal entries is invertible with
entrywise nonnegative inverse (a nonsingular M-matrix) if and only if its Jacobi matrix has
spectral radius less than one. -/
theorem spectralRadius_map_jacobiMatrix_lt_one_iff (hd : ∀ i, 0 < A i i)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) :
    spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) < 1 ↔
      IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ spectralRadius_map_jacobiMatrix_lt_one_of_inv_nonneg hA h.1 h.2⟩
  have hDu : IsUnit (diagonal A.diag).det := isUnit_det_diagonal_diag fun i ↦ (hd i).ne'.isUnit
  -- The Jacobi splitting `A = D - (D - A)` is regular, with iteration matrix `jacobiMatrix A`.
  have hJ : jacobiMatrix A = (diagonal A.diag)⁻¹ * (diagonal A.diag - A) := by
    rw [← diagonal_diag_mul_jacobiMatrix fun i ↦ (hd i).ne'.isUnit,
      nonsing_inv_mul_cancel_left _ _ hDu]
  rw [hJ] at h
  refine (spectralRadius_inv_mul_lt_one_iff (sub_sub_cancel _ _).symm
    ((isUnit_iff_isUnit_det _).2 hDu) (fun i j ↦ ?_) (fun i j ↦ ?_)).1 h
  · rw [inv_diagonal_of_ne_zero (v := A.diag) fun i ↦ (hd i).ne', diagonal_apply]
    split_ifs with hij
    · subst hij
      exact inv_nonneg.2 (hd i).le
    · exact le_rfl
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simpa [diagonal_apply_ne _ hij] using hA i j hij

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
