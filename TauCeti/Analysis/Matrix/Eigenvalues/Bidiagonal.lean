/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Tridiagonal
public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.LinearAlgebra.Matrix.Bidiagonal.Model

/-!
# Gram matrices of bidiagonal matrices

A sequence `q = ((x₀, y₀), …, (xₙ₋₁, yₙ₋₁))` of real pairs gives the lower bidiagonal matrix `B`
with diagonal `x₀, …, xₙ₋₁` and subdiagonal `y₀, …, yₙ₋₂` (`TauCeti.bidiagonalModel`). The Gram
matrix `B Bᵀ` of its rows is symmetric and tridiagonal, with diagonal entries
`x₀², x₁² + y₀², x₂² + y₁², …` and off-diagonal entries `x₀ y₀, x₁ y₁, …`. This file writes it as a
`TauCeti.tridiagonalModel`, so that its eigenvalues and spectral weights are those of that model.

Both matrices are compared by recursion on the size: deleting the first row and column of `B Bᵀ`
gives the Gram matrix of the tail of `q` with `y₀²` added to its corner entry. This operation is
`TauCeti.tridiagonalCornerShift` on the parameters.

## Main definitions

* `TauCeti.bidiagonalGramEntries`: the parameters of the tridiagonal matrix `B Bᵀ`.

## Main results

* `TauCeti.tridiagonalModel_bidiagonalGramEntries`: `B Bᵀ` is the tridiagonal matrix with the
  parameters `TauCeti.bidiagonalGramEntries`.
* `TauCeti.bidiagonalGramEntries_cons`: the recursion for these parameters.
* `TauCeti.continuous_bidiagonalModel`: the bidiagonal matrix is a continuous function of its
  parameters.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory selfAdjoint

namespace TauCeti

variable {n : ℕ}

/-- The bidiagonal matrix is a continuous function of its parameters. -/
@[fun_prop]
theorem continuous_bidiagonalModel {R : Type*} [Zero R] [TopologicalSpace R] :
    Continuous (bidiagonalModel : (Fin n → R × R) → Matrix (Fin n) (Fin n) R) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [bidiagonalModel_apply]
  split_ifs <;> fun_prop

/-- The parameters of the tridiagonal Gram matrix `B Bᵀ` of the bidiagonal matrix `B` with the
parameters `q = ((x₀, y₀), (x₁, y₁), …)`: the pairs `(xₖ² + yₖ₋₁², xₖ yₖ)`, without the term
`yₖ₋₁²` for `k = 0`. See `TauCeti.tridiagonalModel_bidiagonalGramEntries`. -/
def bidiagonalGramEntries (q : Fin n → ℝ × ℝ) (k : Fin n) : ℝ × ℝ :=
  ((q k).1 ^ 2 + if (k : ℕ) = 0 then 0 else (q ⟨k - 1, by omega⟩).2 ^ 2, (q k).1 * (q k).2)

/-- Defining formula for `TauCeti.bidiagonalGramEntries`. -/
theorem bidiagonalGramEntries_apply (q : Fin n → ℝ × ℝ) (k : Fin n) :
    bidiagonalGramEntries q k =
      ((q k).1 ^ 2 + if (k : ℕ) = 0 then 0 else (q ⟨k - 1, by omega⟩).2 ^ 2,
        (q k).1 * (q k).2) :=
  (rfl)

/-- The parameters of the Gram matrix are a measurable function of the entries. -/
@[fun_prop]
theorem measurable_bidiagonalGramEntries :
    Measurable (bidiagonalGramEntries : (Fin n → ℝ × ℝ) → Fin n → ℝ × ℝ) := by
  refine .of_eval fun k ↦ ?_
  simp only [bidiagonalGramEntries_apply]
  fun_prop

/-- **Recursion for the Gram matrix.** The first pair of parameters of `B Bᵀ` is `(x₀², x₀ y₀)`,
and the others are those of the Gram matrix of the tail of `q` with `y₀²` added to the corner
entry. -/
theorem bidiagonalGramEntries_cons (z : ℝ × ℝ) (q : Fin n → ℝ × ℝ) :
    bidiagonalGramEntries (Fin.cons z q : Fin (n + 1) → ℝ × ℝ) =
      Fin.cons (z.1 ^ 2, z.1 * z.2)
        (tridiagonalCornerShift (z.2 ^ 2) (bidiagonalGramEntries q)) := by
  refine funext (Fin.cases (by simp [bidiagonalGramEntries_apply]) fun k ↦ ?_)
  have hk : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin (n + 1)) = k.castSucc := by ext; simp
  rw [bidiagonalGramEntries_apply, hk, Fin.cons_succ, Fin.cons_succ, tridiagonalCornerShift_apply,
    bidiagonalGramEntries_apply]
  by_cases h₀ : (k : ℕ) = 0
  · have : k.castSucc = 0 := Fin.ext (by simpa using h₀)
    simp [h₀, this]
  · have : k.castSucc = Fin.succ ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, Fin.cons_succ]
    simp [h₀]

/-- **The Gram matrix of a bidiagonal matrix is tridiagonal**, with the parameters
`TauCeti.bidiagonalGramEntries`. -/
@[simp]
theorem tridiagonalModel_bidiagonalGramEntries (q : Fin n → ℝ × ℝ) :
    tridiagonalModel (bidiagonalGramEntries q) = rowGram (bidiagonalModel q) := by
  refine Subtype.ext ?_
  rw [coe_rowGram, conjTranspose_eq_transpose_of_trivial]
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hB (i j : Fin n) : bidiagonalModel q i.succ j.succ =
        bidiagonalModel (fun i ↦ q i.succ) i j :=
      congrFun (congrFun (bidiagonalModel_submatrix_succ q) i) j
    have hT (i j : Fin n) := congrFun (congrFun (tridiagonalModel_submatrix_succ
      (bidiagonalGramEntries q)) i) j
    have hq : bidiagonalGramEntries q = Fin.cons ((q 0).1 ^ 2, (q 0).1 * (q 0).2)
        (tridiagonalCornerShift ((q 0).2 ^ 2) (bidiagonalGramEntries fun i ↦ q i.succ)) := by
      conv_lhs => rw [← Fin.cons_self_tail q, bidiagonalGramEntries_cons, Fin.tail_def]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases <;>
        simp [tridiagonalModel_apply, bidiagonalModel_apply, bidiagonalGramEntries_apply, sq,
          Fin.ext_iff]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp [tridiagonalModel_apply, bidiagonalModel_apply, bidiagonalGramEntries_apply,
          Fin.ext_iff, mul_comm]
      | succ j =>
        -- The lower right block is the Gram matrix of the tail, with `y₀²` added to its corner.
        simp only [submatrix_apply, hq, Fin.cons_succ, ih, Matrix.mul_apply, transpose_apply,
          tridiagonalModel_tridiagonalCornerShift_apply] at hT
        rw [hq, hT, add_comm]
        simp only [transpose_apply, hB]
        congr 1
        simp only [bidiagonalModel_apply, Fin.succ_ne_zero, Fin.val_succ, Fin.val_zero, ↓reduceIte,
          Nat.add_right_cancel_iff]
        grind

/-- The ordered eigenvalues of the Gram matrix are a measurable function of the entries of the
bidiagonal matrix. -/
theorem measurable_orderedEigenvalues_rowGram_bidiagonalModel :
    Measurable fun q : Fin n → ℝ × ℝ ↦ orderedEigenvalues (rowGram (bidiagonalModel q)) := by
  simp only [← tridiagonalModel_bidiagonalGramEntries]
  exact measurable_orderedEigenvalues_tridiagonalModel.comp measurable_bidiagonalGramEntries

end TauCeti
