/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.Matroid.Linear.Basic

/-!
# The row matroid of a matrix

The row matroid of a matrix `A` over a field is the linear matroid of the family of its rows. Its
rank function is the rank of matrices: the rank of a set of rows is the rank of the submatrix
formed by these rows.

## Main results

* `Matroid.IsLinearMatroid.eRk_eq_rank_submatrix`: the rank of a finite set of rows is the rank of
  the submatrix of these rows.
* `Matroid.IsLinearMatroid.eRank_eq_rank`: the rank of the row matroid is the rank of the matrix.
-/

public section

open Set

namespace Matroid.IsLinearMatroid

variable {K m n : Type*} [Field K] [Finite n] {M : Matroid m} {A : Matrix m n K}

/-- The rank of a finite set of rows in the row matroid of a matrix is the rank of the submatrix
formed by these rows. -/
theorem eRk_eq_rank_submatrix (h : M.IsLinearMatroid K A.row) (s : Set m) [Finite s] :
    M.eRk s = (A.submatrix ((↑) : s → m) id).rank := by
  have hrow : (A.submatrix ((↑) : s → m) id).row = fun i : s ↦ A.row i :=
    funext fun i ↦ by rw [Matrix.row_submatrix_eq_comp, Function.comp_id]
  rw [h.eRk_eq_finrank, image_eq_range, ← Matrix.finrank_span_range_row, hrow]

/-- The rank of the row matroid of a matrix is the rank of the matrix. -/
theorem eRank_eq_rank [Finite m] (h : M.IsLinearMatroid K A.row) : M.eRank = A.rank := by
  rw [← eRk_ground, h.ground_eq, h.eRk_eq_finrank, image_univ, Matrix.finrank_span_range_row]

end Matroid.IsLinearMatroid
