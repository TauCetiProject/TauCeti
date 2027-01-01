/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Echelon.Span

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

/-- Keeping only the pivot columns preserves the rank of the original matrix. -/
@[simp]
theorem rank_submatrix_pivotColumn {F : Type*} [Field F] [DecidableEq F]
    (A : Matrix (Fin m) (Fin n) F) :
    (A.submatrix id (pivotColumn (List.ofFn A))).rank = A.rank := by
  refine (rank_submatrix_le_of_finite_width _ _ _).antisymm ?_
  exact (congrArg Matrix.rank A.submatrix_pivotColumn_mul_rowReduceMatrix).symm.trans_le
    (rank_mul_le_left (A.submatrix id (pivotColumn (List.ofFn A))) (rowReduceMatrix (List.ofFn A)))

variable {F ι κ : Type*} [DivisionRing F] [DecidableEq F]
variable (A : Matrix ι κ F) (r : Fin m ≃ ι) (c : Fin n ≃ κ)
  (h : LinearIndependent F A.row)

include h in
/-- For independent rows there is one pivot per original row, in any enumerations. -/
theorem length_rowReduce_submatrix_eq :
    (rowReduce (List.ofFn (A.submatrix r c))).length = m := by
  let B := A.submatrix r c
  have hB : LinearIndependent F B.row :=
    (h.comp r r.injective).map' (LinearMap.funLeft F F c)
      (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective F F _ c.surjective))
  have hR : LinearIndependent F (rowReduceMatrix (List.ofFn B)).row := by
    refine Fintype.linearIndependent_iff.mpr fun w hw i => ?_
    simpa [Finset.sum_apply, row_apply] using congrFun hw (pivotColumn (List.ofFn B) i)
  have hrows : Set.range B.row = {v | v ∈ List.ofFn B} :=
    Set.ext fun v => (List.mem_ofFn' B v).symm
  have heq := finrank_span_eq_card hR
  rw [range_row_rowReduceMatrix, span_rowReduce, ← hrows, finrank_span_eq_card hB,
    Fintype.card_fin, Fintype.card_fin] at heq
  exact heq.symm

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
  let B := A.submatrix r c
  let e := r.symm.trans (finCongr (A.length_rowReduce_submatrix_eq r c h).symm)
  let R := (rowReduceMatrix (List.ofFn B)).submatrix e c.symm
  have hfactor : A.submatrix id (A.pivotColumnEmbedding r c h) * R = A := by
    have heq : A.submatrix id (A.pivotColumnEmbedding r c h) =
        (B.submatrix id (pivotColumn (List.ofFn B))).submatrix r.symm e := by
      ext i j
      simp [B, e]
    rw [heq, submatrix_mul_equiv, submatrix_pivotColumn_mul_rowReduceMatrix]
    ext i j
    simp [B]
  refine linearIndependent_row_iff_isUnit.mp (vecMul_injective_iff.mp fun v w hvw => ?_)
  apply vecMul_injective_iff.mpr h
  simpa only [vecMul_vecMul, hfactor] using congrArg (fun u => u ᵥ* R) hvw

end Matrix
