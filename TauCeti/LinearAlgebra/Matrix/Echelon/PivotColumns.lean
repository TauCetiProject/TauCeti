/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Echelon.Span
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Selecting a nonsingular minor by Gauss–Jordan elimination

The original columns at the pivots of a row reduction contain the coefficients expressing
each original row in the reduced basis. This gives a rank factorization without keeping
track of the row operations.

For a matrix with independent rows, `Matrix.pivotColumnEmbedding` selects a square
invertible submatrix in the original matrix. The two enumerations specify the order of
elimination and let the caller use arbitrary finite index types.
-/

public section

namespace Matrix

open TauCeti

variable {m n : ℕ}

/-- The original matrix factors as its pivot columns times its nonzero reduced rows. -/
theorem submatrix_pivotColumn_mul_rowReduceMatrix {F : Type*} [DivisionRing F] [DecidableEq F]
    (A : Matrix (Fin m) (Fin n) F) :
    A.submatrix id (pivotColumn (List.ofFn A)) * rowReduceMatrix (List.ofFn A) = A := by
  ext i j
  have h := ((List.ofFn A).mem_span_iff_eq_sum_rowReduceMatrix (A i)).mp
    (Submodule.subset_span ((List.mem_ofFn' A _).mpr ⟨i, rfl⟩))
  rw [Matrix.mul_apply]
  simpa only [submatrix_apply, id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    row_apply] using (congrFun h j).symm

variable {F ι κ : Type*} [Field F] [DecidableEq F]

/-- Keeping only the pivot columns preserves the rank of the original matrix. -/
@[simp]
theorem rank_submatrix_pivotColumn (A : Matrix (Fin m) (Fin n) F) :
    (A.submatrix id (pivotColumn (List.ofFn A))).rank = A.rank := by
  refine (rank_submatrix_le_of_finite_width _ _ _).antisymm ?_
  exact (congrArg Matrix.rank A.submatrix_pivotColumn_mul_rowReduceMatrix).symm.trans_le
    (rank_mul_le_left (A.submatrix id (pivotColumn (List.ofFn A))) (rowReduceMatrix (List.ofFn A)))

variable (A : Matrix ι κ F) (r : Fin m ≃ ι) (c : Fin n ≃ κ)
  (h : LinearIndependent F A.row)

include h in
/-- For independent rows there is one pivot per original row, in any enumerations. -/
theorem length_rowReduce_submatrix_eq :
    (rowReduce (List.ofFn (A.submatrix r c))).length = m := by
  let := Fintype.ofEquiv _ r
  let := Fintype.ofEquiv _ c
  rw [length_rowReduce_ofFn, rank_submatrix, h.rank_matrix, ← Fintype.card_congr r,
    Fintype.card_fin]

/-- The pivot columns of a full row rank matrix in the supplied enumerations, indexed
by the original row type. -/
def pivotColumnEmbedding : ι ↪ κ where
  toFun i := c (pivotColumn (List.ofFn (A.submatrix r c))
    (Fin.cast (A.length_rowReduce_submatrix_eq r c h).symm (r.symm i)))
  inj' := c.injective.comp ((pivotColumn_injective _).comp
    ((Fin.cast_injective _).comp r.symm.injective))

/-- The column assigned to the `i`-th row is the `i`-th pivot in the sweep. -/
@[simp]
theorem pivotColumnEmbedding_apply (i : ι) :
    A.pivotColumnEmbedding r c h i = c (pivotColumn (List.ofFn (A.submatrix r c))
      (Fin.cast (A.length_rowReduce_submatrix_eq r c h).symm (r.symm i))) := (rfl)

/-- The pivot columns of a full row rank matrix give an invertible square restriction. -/
theorem isUnit_submatrix_pivotColumnEmbedding [Fintype ι] [DecidableEq ι] :
    IsUnit (A.submatrix id (A.pivotColumnEmbedding r c h)) := by
  let := Fintype.ofEquiv _ c
  let B := A.submatrix r c
  let e := finCongr (A.length_rowReduce_submatrix_eq r c h).symm
  have heq : (A.submatrix id (A.pivotColumnEmbedding r c h)).submatrix r r =
      (B.submatrix id (pivotColumn (List.ofFn B))).submatrix (Equiv.refl _) e := by
    ext i j
    simp [B, e]
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← rank_eq_card_iff_det_ne_zero,
    ← rank_submatrix _ r r, heq, rank_submatrix, rank_submatrix_pivotColumn]
  exact (A.rank_submatrix r c).trans h.rank_matrix

end Matrix
