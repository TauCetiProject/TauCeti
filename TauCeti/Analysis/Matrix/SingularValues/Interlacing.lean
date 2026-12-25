/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Interlacing of singular values under deletion of rows or columns

Let `A` be an `m × n` matrix over `ℝ` or `ℂ` and let `B` be obtained from `A` by keeping the rows
selected by an embedding `e : p ↪ m`. With the singular values `σ₀ ≥ σ₁ ≥ ⋯` of
`Matrix.toEuclideanLin`, decreasing and equal to `0` past the dimension,
`σ_{i + (|m| - |p|)}(A) ≤ σᵢ(B) ≤ σᵢ(A)`
for every `i : ℕ`. The same holds when columns are selected instead of rows. Deleting one row or
one column gives the interlacing inequalities `σᵢ₊₁(A) ≤ σᵢ(B) ≤ σᵢ(A)`
[Horn–Johnson, Theorem 7.3.9]. Because the singular values are extended by zero, no case
distinction on the shape of `A` is needed.

The Gram matrix `B * Bᴴ` of the selected rows is the principal submatrix of `A * Aᴴ` selected by
`e`, so the statement for rows is Cauchy's interlacing theorem for `A * Aᴴ`, read through the
identification of the eigenvalues of a Gram matrix with the squared singular values. Past the
number of selected rows the middle term vanishes, and so does the left one. The statement for
columns follows by passing to the conjugate transpose, which has the same singular values.

## Main results

* `Matrix.singularValues_submatrix_rows_le`,
  `Matrix.singularValues_le_singularValues_submatrix_rows`: the two bounds
  `σ_{i + (|m| - |p|)}(A) ≤ σᵢ(B) ≤ σᵢ(A)` for a selection of rows.
* `Matrix.singularValues_submatrix_cols_le`,
  `Matrix.singularValues_le_singularValues_submatrix_cols`: the same for a selection of columns.
* `Matrix.singularValues_submatrix_equiv`: reindexing the rows and the columns along equivalences
  changes no singular value.
* `Matrix.singularValues_submatrix_rows_interlace`, `Matrix.singularValues_submatrix_interlace`:
  both bounds together, for rows and for columns.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 7.3.9, p. 419.
-/

public section

namespace Matrix

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

section Rows

variable [DecidableEq n]

omit [Fintype m] in
/-- The decreasing eigenvalues of `A * Aᴴ` reindexed by a row selection map `e`
are the squared singular values of the row submatrix `A.submatrix e id`. -/
theorem eigenvalues₀_submatrix_mul_conjTranspose_self_eq_sq_singularValues [DecidableEq p]
    (A : Matrix m n 𝕜) (e : p → m) (i : Fin (Fintype.card p)) :
    ((isHermitian_mul_conjTranspose_self A).submatrix e).eigenvalues₀ i =
      (toEuclideanLin (A.submatrix e id)).singularValues i ^ 2 := by
  have hgram : (A * Aᴴ).submatrix e e = A.submatrix e id * (A.submatrix e id)ᴴ := by
    rw [submatrix_mul _ _ e id e Function.bijective_id, conjTranspose_submatrix]
  rw [IsHermitian.eigenvalues₀_congr hgram _ (isHermitian_mul_conjTranspose_self _),
    eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues]

/-- Selecting rows by an embedding can only decrease each singular value. -/
theorem singularValues_submatrix_rows_le (A : Matrix m n 𝕜) (e : p ↪ m) (i : ℕ) :
    (toEuclideanLin (A.submatrix e id)).singularValues i ≤ (toEuclideanLin A).singularValues i := by
  classical
  by_cases hi : i < Fintype.card p
  · have hle := (isHermitian_mul_conjTranspose_self A).eigenvalues₀_submatrix_le e ⟨i, hi⟩
    rw [eigenvalues₀_submatrix_mul_conjTranspose_self_eq_sq_singularValues,
      eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues] at hle
    exact (sq_le_sq₀ ((toEuclideanLin (A.submatrix e id)).singularValues_nonneg i)
      ((toEuclideanLin A).singularValues_nonneg i)).mp hle
  · rw [(toEuclideanLin (A.submatrix e id)).singularValues_of_finrank_le_right
      (finrank_euclideanSpace.trans_le (le_of_not_gt hi))]
    exact (toEuclideanLin A).singularValues_nonneg i

/-- Selecting `|p|` of the `|m|` rows of a matrix by an embedding lowers the singular value of
index `i` at most to the singular value of index `i + (|m| - |p|)` of the full matrix. -/
theorem singularValues_le_singularValues_submatrix_rows (A : Matrix m n 𝕜) (e : p ↪ m) (i : ℕ) :
    (toEuclideanLin A).singularValues (i + (Fintype.card m - Fintype.card p)) ≤
      (toEuclideanLin (A.submatrix e id)).singularValues i := by
  classical
  have hpm : Fintype.card p ≤ Fintype.card m := Fintype.card_le_of_embedding e
  by_cases hi : i < Fintype.card p
  · have hle := (isHermitian_mul_conjTranspose_self A).eigenvalues₀_le_eigenvalues₀_submatrix e
      ⟨i, hi⟩
    rw [eigenvalues₀_submatrix_mul_conjTranspose_self_eq_sq_singularValues,
      eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues] at hle
    exact (sq_le_sq₀ ((toEuclideanLin A).singularValues_nonneg _)
      ((toEuclideanLin (A.submatrix e id)).singularValues_nonneg i)).mp hle
  · rw [(toEuclideanLin A).singularValues_of_finrank_le_right
      (finrank_euclideanSpace.trans_le (by omega))]
    exact (toEuclideanLin (A.submatrix e id)).singularValues_nonneg i

/-- **Interlacing of singular values under selection of rows.** If `B` consists of `|p|` of the
`|m|` rows of `A`, then `σ_{i + (|m| - |p|)}(A) ≤ σᵢ(B) ≤ σᵢ(A)` for every `i`, with the singular
values extended by zero past the dimension. Deleting one row gives
`σᵢ₊₁(A) ≤ σᵢ(B) ≤ σᵢ(A)`. -/
theorem singularValues_submatrix_rows_interlace (A : Matrix m n 𝕜) (e : p ↪ m) (i : ℕ) :
    (toEuclideanLin A).singularValues (i + (Fintype.card m - Fintype.card p)) ≤
        (toEuclideanLin (A.submatrix e id)).singularValues i ∧
      (toEuclideanLin (A.submatrix e id)).singularValues i ≤ (toEuclideanLin A).singularValues i :=
  ⟨singularValues_le_singularValues_submatrix_rows A e i, singularValues_submatrix_rows_le A e i⟩

end Rows

section Columns

variable [DecidableEq p] [DecidableEq n]

/-- Selecting columns by an embedding can only decrease each singular value. -/
theorem singularValues_submatrix_cols_le (A : Matrix m n 𝕜) (e : p ↪ n) (i : ℕ) :
    (toEuclideanLin (A.submatrix id e)).singularValues i ≤ (toEuclideanLin A).singularValues i := by
  classical
  simpa only [← conjTranspose_submatrix, singularValues_toEuclideanLin_conjTranspose] using
    singularValues_submatrix_rows_le Aᴴ e i

/-- Reindexing the rows and the columns of a matrix along equivalences does not change its singular
values. -/
@[simp]
theorem singularValues_submatrix_equiv [Fintype q] (A : Matrix m n 𝕜) (e : q ≃ m) (f : p ≃ n) :
    (toEuclideanLin (A.submatrix e f)).singularValues = (toEuclideanLin A).singularValues := by
  ext i
  refine le_antisymm ?_ ?_
  · exact (singularValues_submatrix_cols_le (A.submatrix e id) f.toEmbedding i).trans
      (singularValues_submatrix_rows_le A e.toEmbedding i)
  · have h := (singularValues_submatrix_cols_le ((A.submatrix e f).submatrix e.symm id)
      f.symm.toEmbedding i).trans (singularValues_submatrix_rows_le _ e.symm.toEmbedding i)
    rwa [show ((A.submatrix e f).submatrix e.symm id).submatrix id f.symm.toEmbedding = A by
      ext; simp] at h

/-- Selecting `|p|` of the `|n|` columns of a matrix by an embedding lowers the singular value of
index `i` at most to the singular value of index `i + (|n| - |p|)` of the full matrix. -/
theorem singularValues_le_singularValues_submatrix_cols (A : Matrix m n 𝕜) (e : p ↪ n) (i : ℕ) :
    (toEuclideanLin A).singularValues (i + (Fintype.card n - Fintype.card p)) ≤
      (toEuclideanLin (A.submatrix id e)).singularValues i := by
  classical
  simpa only [← conjTranspose_submatrix, singularValues_toEuclideanLin_conjTranspose] using
    singularValues_le_singularValues_submatrix_rows Aᴴ e i

/-- **Interlacing of singular values under selection of columns**
[Horn–Johnson, Theorem 7.3.9]. If `B` consists of `|p|` of the `|n|` columns of `A`, then
`σ_{i + (|n| - |p|)}(A) ≤ σᵢ(B) ≤ σᵢ(A)` for every `i`, with the singular values extended by zero
past the dimension. Deleting one column gives `σᵢ₊₁(A) ≤ σᵢ(B) ≤ σᵢ(A)`, whatever the shape of
`A`. -/
theorem singularValues_submatrix_interlace (A : Matrix m n 𝕜) (e : p ↪ n) (i : ℕ) :
    (toEuclideanLin A).singularValues (i + (Fintype.card n - Fintype.card p)) ≤
        (toEuclideanLin (A.submatrix id e)).singularValues i ∧
      (toEuclideanLin (A.submatrix id e)).singularValues i ≤ (toEuclideanLin A).singularValues i :=
  ⟨singularValues_le_singularValues_submatrix_cols A e i, singularValues_submatrix_cols_le A e i⟩

end Columns

end Matrix
