/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Rank and independent rows of a matrix without its zero columns

The rank of a matrix is the dimension of the span of its columns, so columns that are zero can be
left out, and columns can be repeated, without changing it. They also play no role in the linear
relations between the rows.

## Main statements

* `Matrix.rank_submatrix_id_of_col_eq_zero`: a choice of columns which misses only zero columns
  has the rank of the whole matrix.
* `Matrix.linearIndepOn_row_submatrix_id_iff_of_col_eq_zero`: for such a choice of columns, a set
  of rows is linearly independent exactly when it is in the whole matrix.
-/

public section

namespace Matrix

/-- **Zero columns do not change the rank.** If every column of `A` outside the range of `f` is
zero, then the columns of `A` chosen by `f`, possibly with repetitions, form a matrix with the
rank of `A`. -/
theorem rank_submatrix_id_of_col_eq_zero {R m n n₀ : Type*} [Semiring R] {A : Matrix m n R}
    {f : n₀ → n} (h : ∀ j ∉ Set.range f, A.col j = 0) : (A.submatrix id f).rank = A.rank := by
  have hcol : (A.submatrix id f).col = A.col ∘ f := funext fun j ↦ col_submatrix_eq_comp A id f j
  rw [← finrank_span_range_col, ← finrank_span_range_col, hcol,
    ← Submodule.span_range_eq_span_range_comp_of_eq_zero f h]

/-- **Zero columns do not change the independence of rows.** If every column of `A` outside the
range of `f` is zero, then a set of rows is linearly independent in the matrix of the columns of `A`
chosen by `f` exactly when it is linearly independent in `A`. -/
theorem linearIndepOn_row_submatrix_id_iff_of_col_eq_zero {R m n n₀ : Type*} [Semiring R]
    {A : Matrix m n R} {f : n₀ → n} (h : ∀ j ∉ Set.range f, A.col j = 0) {s : Set m} :
    LinearIndepOn R (A.submatrix id f).row s ↔ LinearIndepOn R A.row s := by
  have hrow : (A.submatrix id f).row = LinearMap.funLeft R R f ∘ A.row :=
    funext fun i ↦ row_submatrix_eq_comp A id f i
  rw [hrow]
  refine (LinearMap.funLeft R R f).linearIndepOn_iff_of_injOn fun x hx y hy hxy ↦
    funext fun j ↦ ?_
  by_cases hj : j ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hj
    simpa only [LinearMap.funLeft_apply] using congrFun hxy k
  · -- The coordinate `j` vanishes on the rows, so it vanishes on their span.
    have hzero : Set.EqOn (LinearMap.proj j : (n → R) →ₗ[R] R) (0 : (n → R) →ₗ[R] R)
        (A.row '' s) := by
      rintro _ ⟨i, _, rfl⟩
      simpa using congrFun (h j hj) i
    have h0 (z) (hz : z ∈ Submodule.span R (A.row '' s)) : z j = 0 := by
      simpa using LinearMap.eqOn_span hzero hz
    rw [h0 x hx, h0 y hy]

end Matrix
