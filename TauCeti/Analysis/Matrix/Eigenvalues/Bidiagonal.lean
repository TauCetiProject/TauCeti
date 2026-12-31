/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Tridiagonal
public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.LinearAlgebra.Matrix.Bidiagonal
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Corner

/-!
# Gram matrices of bidiagonal matrices

A sequence `q = ((x₀, y₀), …, (xₙ₋₁, yₙ₋₁))` of real pairs gives the lower bidiagonal matrix `B`
with diagonal `x₀, …, xₙ₋₁` and subdiagonal `y₀, …, yₙ₋₂`. The Gram matrix `B Bᵀ` of its rows is
symmetric and tridiagonal, with diagonal entries `x₀², x₁² + y₀², x₂² + y₁², …` and off-diagonal
entries `x₀ y₀, x₁ y₁, …`. This file writes it as a `TauCeti.tridiagonalModel`, so that its
eigenvalues and spectral weights are those of that model.

Both matrices are compared by recursion on the size. Deleting the first row and column of `B Bᵀ`
gives the Gram matrix of the tail of `q` with `y₀²` added to its corner entry. Conversely, one step
of Gaussian elimination on the tridiagonal matrix `T` with first entries `(a, b)` leaves the
tridiagonal matrix of the tail with `b² / a` subtracted from its corner entry. So the operation
`T ↦ T + c e₀ e₀ᵀ`, written `TauCeti.tridiagonalCornerShift` on the parameters, is part of both
recursions, and the second one decides whether `T` is positive definite and finds its determinant.

## Main definitions

* `TauCeti.bidiagonalModel`: the lower bidiagonal matrix of a sequence of pairs.
* `TauCeti.bidiagonalGramEntries`: the parameters of the tridiagonal matrix `B Bᵀ`.
* `TauCeti.tridiagonalCornerShift`: the parameters of the tridiagonal matrix `T + c e₀ e₀ᵀ`.

## Main results

* `TauCeti.tridiagonalModel_bidiagonalGramEntries`: `B Bᵀ` is the tridiagonal matrix with the
  parameters `TauCeti.bidiagonalGramEntries`.
* `TauCeti.bidiagonalGramEntries_cons`: the recursion for these parameters.
* `TauCeti.posDef_tridiagonalModel_cons_iff`, `TauCeti.det_tridiagonalModel_cons`: positive
  definiteness and determinant of a tridiagonal matrix by elimination of the first column.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory selfAdjoint

namespace TauCeti

variable {n : ℕ}

/-! ### Shifting the corner entry of a tridiagonal matrix -/

/-- The parameters of the tridiagonal matrix `T + c e₀ e₀ᵀ`, where `T` has the parameters `p`: the
number `c` is added to the first diagonal entry. In size zero there is nothing to change. -/
def tridiagonalCornerShift (c : ℝ) (p : Fin n → ℝ × ℝ) (k : Fin n) : ℝ × ℝ :=
  ((p k).1 + if (k : ℕ) = 0 then c else 0, (p k).2)

/-- Defining formula for `TauCeti.tridiagonalCornerShift`. -/
theorem tridiagonalCornerShift_apply (c : ℝ) (p : Fin n → ℝ × ℝ) (k : Fin n) :
    tridiagonalCornerShift c p k = ((p k).1 + if (k : ℕ) = 0 then c else 0, (p k).2) :=
  (rfl)

/-- Adding zero to the corner entry changes nothing. -/
@[simp]
theorem tridiagonalCornerShift_zero (p : Fin n → ℝ × ℝ) : tridiagonalCornerShift 0 p = p := by
  ext k <;> simp [tridiagonalCornerShift_apply]

/-- The shift changes only the first pair of parameters. -/
@[simp]
theorem tridiagonalCornerShift_cons (c : ℝ) (z : ℝ × ℝ) (p : Fin n → ℝ × ℝ) :
    tridiagonalCornerShift c (Fin.cons z p : Fin (n + 1) → ℝ × ℝ) =
      Fin.cons (z.1 + c, z.2) p := by
  refine funext (Fin.cases ?_ fun k ↦ ?_) <;> simp [tridiagonalCornerShift_apply]

/-- The shifted parameters are a measurable function of the shift and the parameters. -/
@[fun_prop]
theorem measurable_uncurry_tridiagonalCornerShift :
    Measurable fun z : ℝ × (Fin n → ℝ × ℝ) ↦ tridiagonalCornerShift z.1 z.2 := by
  refine .of_eval fun k ↦ ?_
  simp only [tridiagonalCornerShift_apply]
  fun_prop

/-- The entries of the tridiagonal matrix with shifted corner entry. -/
theorem tridiagonalModel_tridiagonalCornerShift_apply (c : ℝ) (p : Fin n → ℝ × ℝ) (i j : Fin n) :
    (tridiagonalModel (tridiagonalCornerShift c p) : Matrix (Fin n) (Fin n) ℝ) i j =
      (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ) i j +
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0 := by
  simp only [tridiagonalModel_apply, tridiagonalCornerShift_apply]
  grind

/-! ### Elimination of the first column of a tridiagonal matrix -/

/-- The Schur complement of the first diagonal entry `a` of a tridiagonal matrix is the tridiagonal
matrix of the tail of the parameters with `b² / a` subtracted from its corner entry. -/
private theorem schur_tridiagonalModel_cons (a b : ℝ) (p : Fin n → ℝ × ℝ) :
    (of fun i j : Fin n ↦
      (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ j.succ -
        (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ 0 *
          (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j.succ /
        (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0) =
      tridiagonalModel (tridiagonalCornerShift (-(b ^ 2 / a)) p) := by
  ext i j
  have h := congrFun (congrFun (tridiagonalModel_submatrix_succ
    (Fin.cons (a, b) p : Fin (n + 1) → ℝ × ℝ)) i) j
  simp only [submatrix_apply, Fin.cons_succ] at h
  rw [tridiagonalModel_tridiagonalCornerShift_apply, of_apply, h]
  simp only [tridiagonalModel_apply, Fin.cons_zero, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
    Fin.val_succ, Fin.val_zero, ↓reduceIte]
  grind

/-- **Positive definiteness by elimination.** The tridiagonal matrix with first diagonal and
off-diagonal entries `a` and `b` is positive definite exactly when `a > 0` and the tridiagonal
matrix of the other parameters, with `b² / a` subtracted from its corner entry, is positive
definite. -/
theorem posDef_tridiagonalModel_cons_iff (a b : ℝ) (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef ↔
      0 < a ∧ (tridiagonalModel (tridiagonalCornerShift (-(b ^ 2 / a)) p) :
        Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [(isHermitian_coe _).posDef_iff_pos_and_posDef_sub_div, schur_tridiagonalModel_cons]
  simp [tridiagonalModel_apply]

/-- **The determinant by elimination.** The determinant of the tridiagonal matrix with first
diagonal entry `a ≠ 0` and first off-diagonal entry `b` is `a` times the determinant of the
tridiagonal matrix of the other parameters with `b² / a` subtracted from its corner entry. -/
theorem det_tridiagonalModel_cons {a : ℝ} (ha : a ≠ 0) (b : ℝ) (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det =
      a * (tridiagonalModel (tridiagonalCornerShift (-(b ^ 2 / a)) p) :
        Matrix (Fin n) (Fin n) ℝ).det := by
  have h₀ : (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 =
    a := by simp [tridiagonalModel_apply]
  rw [det_eq_mul_det_sub_div _ (h₀.symm ▸ ha), schur_tridiagonalModel_cons, h₀]

/-! ### Bidiagonal matrices and their Gram matrices -/

/-- The real lower bidiagonal matrix with the diagonal `(q 0).1, …, (q (n - 1)).1` and the
subdiagonal entries `(q 0).2, …, (q (n - 2)).2`, where `(q k).2` is the entry at `(k + 1, k)`. The
last subdiagonal parameter `(q (n - 1)).2` is not used; it makes the parameters of the matrix
without its first row and column the tail of `q`, as in `TauCeti.tridiagonalModel`. -/
def bidiagonalModel (q : Fin n → ℝ × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ if i = j then (q i).1 else if (i : ℕ) = j + 1 then (q j).2 else 0

/-- The entries of `TauCeti.bidiagonalModel`. -/
theorem bidiagonalModel_apply (q : Fin n → ℝ × ℝ) (i j : Fin n) :
    bidiagonalModel q i j =
      if i = j then (q i).1 else if (i : ℕ) = j + 1 then (q j).2 else 0 :=
  (rfl)

/-- The transpose of `TauCeti.bidiagonalModel` is upper bidiagonal. -/
theorem isUpperBidiagonal_transpose_bidiagonalModel (q : Fin n → ℝ × ℝ) :
    (bidiagonalModel q)ᵀ.IsUpperBidiagonal := by
  refine isUpperBidiagonal_def.2 fun i j hij ↦ ?_
  rw [transpose_apply, bidiagonalModel_apply] at hij
  grind

/-- Deleting the first row and column gives the bidiagonal matrix of the tail of the parameters. -/
@[simp]
theorem bidiagonalModel_submatrix_succ (q : Fin (n + 1) → ℝ × ℝ) :
    (bidiagonalModel q).submatrix Fin.succ Fin.succ = bidiagonalModel fun i ↦ q i.succ := by
  ext i j
  simp [bidiagonalModel_apply]

/-- With zero subdiagonal entries, the bidiagonal matrix is the diagonal matrix. -/
@[simp]
theorem bidiagonalModel_prodMk_zero (x : Fin n → ℝ) :
    bidiagonalModel (fun i ↦ (x i, 0)) = diagonal x := by
  ext i j
  simp [bidiagonalModel_apply, diagonal_apply]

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
      conv_lhs => rw [← Fin.cons_self_tail q, bidiagonalGramEntries_cons]
      rfl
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
