/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank and independent rows of a matrix without its zero columns

The rank of a matrix is the dimension of the span of its columns, so columns that are zero can be
left out, and columns can be repeated, without changing it. They also play no role in the linear
relations between the rows.

## Main statements

* `Matrix.rank_submatrix_id_of_col_eq_zero`: a choice of columns which misses only zero columns
  has the rank of the whole matrix.
* `Matrix.linearIndepOn_row_submatrix_id_iff`: for such a choice of columns, a set of rows is
  linearly independent exactly when it is in the whole matrix.
-/

public section

namespace Matrix

/-- **Zero columns do not change the rank.** If every column of `A` outside the range of `f` is
zero, then the columns of `A` chosen by `f`, possibly with repetitions, form a matrix with the
rank of `A`. -/
theorem rank_submatrix_id_of_col_eq_zero {R m n n₀ : Type*} [Semiring R] {A : Matrix m n R}
    {f : n₀ → n} (h : ∀ j ∉ Set.range f, A.col j = 0) : (A.submatrix id f).rank = A.rank := by
  rw [← finrank_span_range_col, ← finrank_span_range_col]
  suffices hs : Submodule.span R (Set.range (A.submatrix id f).col) =
      Submodule.span R (Set.range A.col) by rw [hs]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨j, rfl⟩
    exact ⟨f j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hj
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [h j hj]
      exact Submodule.zero_mem _

/-- **Zero columns do not change the independence of rows.** If every column of `A` outside the
range of `f` is zero, then a set of rows is linearly independent in the matrix of the columns of `A`
chosen by `f` exactly when it is linearly independent in `A`. -/
theorem linearIndepOn_row_submatrix_id_iff {R m n n₀ : Type*} [Semiring R] {A : Matrix m n R}
    {f : n₀ → n} (h : ∀ j ∉ Set.range f, A.col j = 0) {s : Set m} :
    LinearIndepOn R (A.submatrix id f).row s ↔ LinearIndepOn R A.row s := by
  refine (LinearMap.funLeft R R f).linearIndepOn_iff_of_injOn fun x hx y hy hxy ↦
    funext fun j ↦ ?_
  have hzero (z) (hz : z ∈ Submodule.span R (A.row '' s)) (j) (hj : j ∉ Set.range f) : z j = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i, _, rfl⟩ := hz; exact congrFun (h j hj) i
    | zero => rfl
    | add z w _ _ hz hw => rw [Pi.add_apply, hz, hw, add_zero]
    | smul a z _ hz => rw [Pi.smul_apply, hz, smul_zero]
  by_cases hj : j ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hj
    exact congrFun hxy k
  · rw [hzero x hx j hj, hzero y hy j hj]

end Matrix
