/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Divisibility
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Smul

/-!
# Column rank and independence along mutation words

Mutation words preserve the cardinal rank and column independence of extended exchange matrices
over any ring, including for infinite row and column types. The chosen
symmetrizer supplies the zero mutable diagonal needed by the one-step factorization.
See `ExchangeMatrix.Factorization` for the one-step results and their references.

Each polynomial exchange column is its degree times the corresponding divided column.
The theorem `dvd_matrixMutationWord_iff` propagates divisibility along the word, so the divided
columns retain independence over any ring where the degrees are regular.
-/

public noncomputable section

namespace TauCeti.ExchangeMatrix

variable {I K : Type*} [DecidableEq I] [DecidableEq K]
    {row : K ↪ I} (B : ExchangeMatrix row) {R : Type*} [Ring R]

/-- A mutation word preserves the cardinal rank of the column span over any ring. -/
@[simp]
theorem cRank_matrixMutationWord (w : List K) :
    ((matrixMutationWord row B.matrix w).map ((↑) : ℤ → R)).cRank =
      (B.matrix.map ((↑) : ℤ → R)).cRank := by
  induction w generalizing B with
  | nil => simp
  | cons k w ih =>
    rw [matrixMutationWord_cons, ← mutation_matrix, ih, mutation_matrix]
    exact cRank_matrixMutation row B.matrix k (B.matrix_row_self k)

/-- A mutation word preserves the finrank of the column span over any ring. -/
@[simp]
theorem rank_matrixMutationWord (w : List K) :
    ((matrixMutationWord row B.matrix w).map ((↑) : ℤ → R)).rank =
      (B.matrix.map ((↑) : ℤ → R)).rank := by
  rw [← Matrix.cRank_toNat_eq_rank, ← Matrix.cRank_toNat_eq_rank, B.cRank_matrixMutationWord]

/-- Mutation words preserve column independence. No full-rank assumption is imposed on the
principal block, and the scalar ring is allowed to be trivial. -/
@[simp]
theorem linearIndependent_col_matrixMutationWord_iff (w : List K) :
    LinearIndependent R ((matrixMutationWord row B.matrix w).map ((↑) : ℤ → R)).col ↔
      LinearIndependent R (B.matrix.map ((↑) : ℤ → R)).col := by
  induction w generalizing B with
  | nil => simp
  | cons k w ih =>
    rw [matrixMutationWord_cons, ← mutation_matrix, ih, mutation_matrix]
    exact linearIndependent_col_matrixMutation_iff row B.matrix k (B.matrix_row_self k)

/-- Exact division of polynomial exchange columns preserves independence along every mutation
word, provided each degree acts injectively on the scalar ring. Each degree `r j` is assumed
to divide every entry of column `j` of the initial matrix. Negative degrees and positive
characteristic are allowed. -/
theorem linearIndependent_col_ediv_matrixMutationWord_iff
    (r : K → ℤ) (hr : ∀ j, IsRightRegular (r j : R))
    (hdiv : ∀ i j, r j ∣ B.matrix i j) (w : List K) :
    LinearIndependent R
        ((Matrix.of fun i j ↦ matrixMutationWord row B.matrix w i j / r j).map
          ((↑) : ℤ → R)).col ↔
      LinearIndependent R (B.matrix.map ((↑) : ℤ → R)).col := by
  have hd (i : I) (j : K) : r j ∣ matrixMutationWord row B.matrix w i j :=
    (dvd_matrixMutationWord_iff (row := row) (B := B.matrix) (d := r j) (j := j) w).mpr
      (fun a ↦ hdiv a j) i
  let v := (Matrix.of fun i j ↦ matrixMutationWord row B.matrix w i j / r j).map
    ((↑) : ℤ → R)
  have hc : (fun j ↦ (r j : R)) • v.col =
      ((matrixMutationWord row B.matrix w).map ((↑) : ℤ → R)).col := by
    ext j i
    simp only [v, Pi.smul_apply', Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Matrix.map_apply, Matrix.of_apply, ← Int.cast_mul, Int.mul_ediv_cancel' (hd i j)]
  rw [← linearIndependent_col_matrixMutationWord_iff B w, ← hc]
  refine ⟨fun h ↦ h.smul_of_isRightRegular hr, fun h ↦ ?_⟩
  apply LinearIndependent.of_smul (w := r)
  simpa only [Pi.smul_def', Int.cast_smul_eq_zsmul] using h

end TauCeti.ExchangeMatrix
