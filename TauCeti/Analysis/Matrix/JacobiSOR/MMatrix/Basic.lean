/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.JacobiSOR
public import TauCeti.Analysis.Matrix.WeakRegularSplitting
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.MMatrix

/-!
# The Jacobi and SOR iterations for nonsingular M-matrices

Let `A` be a real square matrix with nonpositive off-diagonal entries which is invertible with
entrywise nonnegative inverse (a nonsingular M-matrix). This file proves that the spectral radius
over `ℂ` of the Jacobi matrix of `A`, and of its SOR matrix for every relaxation parameter
`0 < ω ≤ 1`, is less than one. By `Matrix.isTopologicallyNilpotent_iff_spectralRadius_map_lt_one`
the powers of these iteration matrices then tend to zero, which is the condition for a stationary
iteration to converge from every starting vector.

Both iteration matrices come from regular splittings, to which the criterion
`Matrix.spectralRadius_inv_mul_lt_one_iff` applies. Write `A = D + L + U` with `D` the diagonal,
`L` the strictly lower and `U` the strictly upper triangular part; the diagonal of `A` is positive
by `Matrix.diag_pos_of_inv_nonneg`.

* The Jacobi splitting `A = D - (D - A)`: `D⁻¹` is diagonal with positive entries, `D - A` has zero
  diagonal and entries `-A i j ≥ 0` off it, and `D⁻¹ * (D - A)` is the Jacobi matrix.
* The SOR splitting `ω • A = (D + ω • L) - ((1 - ω) • D - ω • U)`, whose iteration matrix is
  `sorMatrix A ω`: for `0 < ω ≤ 1` the matrix `D + ω • L` is a lower triangular Z-matrix with
  positive diagonal, so its inverse is nonnegative by `Matrix.IsLowerTriangular.inv_apply_nonneg`,
  and `(1 - ω) • D - ω • U` has entries `(1 - ω) * A i i ≥ 0` on the diagonal, `-ω * A i j ≥ 0`
  above it and `0` below it. The matrix `ω • A` is a nonsingular M-matrix with `A`.

The sign condition cannot be dropped: `A = (1/2) [[1, -1, 1], [1, 1, -1], [-1, 1, 1]]` is the
inverse of the nonnegative `[[1, 1, 0], [0, 1, 1], [1, 0, 1]]`, while its Jacobi matrix has
spectral radius `√3`. Nor can the range of `ω`: for `A = [[1]]`, `sorMatrix A 2 = [[-1]]` and
`sorMatrix A 0 = [[1]]` have spectral radius `1`.

## Main results

* `Matrix.spectralRadius_map_jacobiMatrix_lt_one_iff`: a real matrix with positive diagonal and
  nonpositive off-diagonal entries is a nonsingular M-matrix if and only if its Jacobi matrix has
  spectral radius less than one.
* `Matrix.spectralRadius_map_jacobiMatrix_lt_one_of_inv_nonneg`: the Jacobi matrix of a nonsingular
  M-matrix has spectral radius less than one.
* `Matrix.spectralRadius_map_sorMatrix_lt_one_of_inv_nonneg`: the SOR matrix of a nonsingular
  M-matrix with relaxation parameter `0 < ω ≤ 1` has spectral radius less than one.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 1.32, p. 31, for the Jacobi matrix, and Definition 4.3 and Theorem 4.4, p. 118, for
  regular splittings.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- A real matrix with positive diagonal and nonpositive off-diagonal entries is invertible with
entrywise nonnegative inverse (a nonsingular M-matrix) if and only if its Jacobi matrix has
spectral radius less than one. -/
theorem spectralRadius_map_jacobiMatrix_lt_one_iff [DecidableEq ι] (hd : ∀ i, 0 < A i i)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) :
    spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) < 1 ↔
      IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j := by
  have hDu : IsUnit (diagonal A.diag).det := isUnit_det_diagonal_diag fun i ↦ (hd i).ne'.isUnit
  -- The Jacobi splitting `A = D - (D - A)` is regular, with iteration matrix `jacobiMatrix A`.
  have hJ : jacobiMatrix A = (diagonal A.diag)⁻¹ * (diagonal A.diag - A) := by
    rw [← diagonal_diag_mul_jacobiMatrix fun i ↦ (hd i).ne'.isUnit,
      nonsing_inv_mul_cancel_left _ _ hDu]
  rw [hJ]
  refine spectralRadius_inv_mul_lt_one_iff (sub_sub_cancel _ _).symm
    ((isUnit_iff_isUnit_det _).2 hDu) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [inv_diagonal_of_ne_zero (v := A.diag) fun i ↦ (hd i).ne', diagonal_apply]
    split_ifs with hij
    · subst hij
      exact inv_nonneg.2 (hd i).le
    · exact le_rfl
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simpa [diagonal_apply_ne _ hij] using hA i j hij

/-- The Jacobi matrix of a real matrix with nonpositive off-diagonal entries which is invertible
with entrywise nonnegative inverse (a nonsingular M-matrix) has spectral radius less than one. -/
theorem spectralRadius_map_jacobiMatrix_lt_one_of_inv_nonneg [DecidableEq ι]
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hAu : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) :
    spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) < 1 :=
  (spectralRadius_map_jacobiMatrix_lt_one_iff
    (diag_pos_of_inv_nonneg hA hAu hAinv) hA).2 ⟨hAu, hAinv⟩

/-- The SOR matrix with relaxation parameter `0 < ω ≤ 1` of a real matrix with nonpositive
off-diagonal entries which is invertible with entrywise nonnegative inverse (a nonsingular
M-matrix) has spectral radius less than one. For `ω = 1` this is the Gauss–Seidel matrix. -/
theorem spectralRadius_map_sorMatrix_lt_one_of_inv_nonneg [LinearOrder ι]
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hAu : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) {ω : ℝ}
    (hω₀ : 0 < ω) (hω₁ : ω ≤ 1) :
    spectralRadius ℂ ((sorMatrix A ω).map ((↑) : ℝ → ℂ)) < 1 := by
  have hd := diag_pos_of_inv_nonneg hA hAu hAinv
  have hAd : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hAu
  -- The SOR splitting `ω • A = (D + ω • L) - ((1 - ω) • D - ω • U)` is regular.
  have hM : (diagonal A.diag + ω • strictLowerPart A).IsLowerTriangular :=
    (blockTriangular_diagonal _).add (BlockTriangular.smul (isLowerTriangular_strictLowerPart A) ω)
  have hMinv := hM.inv_apply_nonneg (fun i ↦ by simpa using (hd i).le) fun i j hij ↦ by
    simp only [Matrix.add_apply, diagonal_apply_ne _ hij, Matrix.smul_apply, strictLowerPart_apply,
      smul_eq_mul, zero_add]
    split_ifs
    exacts [mul_nonpos_of_nonneg_of_nonpos hω₀.le (hA i j hij), by simp]
  have hN : ∀ i j, 0 ≤ ((1 - ω) • diagonal A.diag - ω • strictUpperPart A) i j := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simpa using mul_nonneg (sub_nonneg.2 hω₁) (hd i).le
    · simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_ne _ hij,
        strictUpperPart_apply, smul_eq_mul, mul_zero, zero_sub]
      split_ifs
      exacts [neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hω₀.le (hA i j hij)), by simp]
  rw [sorMatrix_def]
  refine (spectralRadius_inv_mul_lt_one_iff
    (eq_sub_of_add_eq' (diagonal_add_smul_strictLowerPart_eq A ω).symm)
    ((isUnit_iff_isUnit_det _).2 (isUnit_det_diagonal_add_smul_strictLowerPart
      (fun i ↦ (hd i).ne'.isUnit) ω)) hMinv hN).2 ⟨?_, fun i j ↦ ?_⟩
  · exact (isUnit_iff_isUnit_det _).2 (by
      rw [det_smul]
      exact ((hω₀.ne'.isUnit).pow _).mul hAd)
  · have := invertibleOfNonzero hω₀.ne'
    rw [Matrix.inv_smul A ω hAd, invOf_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hω₀.le) (hAinv i j)

end Matrix
