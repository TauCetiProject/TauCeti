/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Condensation
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The Schur complement of the first diagonal entry

Let `A` be a square matrix of size `n + 1` over a field, with nonzero corner entry `a = A 0 0`. The
*Schur complement* of `a` is the `n × n` matrix

```text
S i j = A (i + 1) (j + 1) - A (i + 1) 0 · A 0 (j + 1) / a,
```

the lower right block after one step of Gaussian elimination. This file reads off the determinant
and the positive definiteness of `A` from `a` and `S`, for matrices indexed by `Fin (n + 1)`, the
form in which an induction on the size uses them. For block matrices indexed by a sum type see
`Matrix.det_fromBlocks₁₁` and `Matrix.posDef_fromBlocks₂₂_iff`.

## Main results

* `Matrix.det_eq_mul_det_sub_div`: `det A = a · det S`.
* `Matrix.IsHermitian.posDef_iff_pos_and_posDef_sub_div`: a Hermitian matrix `A` over a star-ordered
  field is positive definite exactly when `0 < a` and `S` is positive definite.
-/

public section

namespace Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **Elimination of the first column.** The determinant of a matrix with nonzero first diagonal
entry is that entry times the determinant of its Schur complement. This is Chiò's condensation
`Matrix.mul_det_condensation_eq_pow_mul_det` divided by the corner entry. -/
theorem det_eq_mul_det_sub_div (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h₀ : A 0 0 ≠ 0) :
    A.det = A 0 0 *
      (of fun i j : Fin n ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).det := by
  have hS : (of fun i j : Fin n ↦ A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) =
      A 0 0 • of fun i j : Fin n ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 := by
    ext i j
    rw [Matrix.smul_apply, of_apply, of_apply, smul_eq_mul]
    field_simp
  apply mul_left_cancel₀ (pow_ne_zero n h₀)
  rw [← mul_det_condensation_eq_pow_mul_det, hS, det_smul, Fintype.card_fin]
  ring

/-- **Positive definiteness and the Schur complement of the first entry.** A Hermitian matrix over a
star-ordered field is positive definite exactly when its first diagonal entry is positive and the
Schur complement of that entry is positive definite. This is `Matrix.posDef_fromBlocks₂₂_iff` for a
block of size one, in the indexing by `Fin (n + 1)`. -/
theorem IsHermitian.posDef_iff_pos_and_posDef_sub_div [PartialOrder K] [StarRing K]
    [StarOrderedRing K] {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < A 0 0 ∧
      (of fun i j : Fin n ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).PosDef := by
  by_cases h₀ : 0 < A 0 0
  swap
  · exact iff_of_false (fun h ↦ h₀ h.diag_pos) fun h ↦ h₀ h.1
  -- Reindex so that the first row and column form the lower right block, of size one.
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
  let D : Matrix Unit Unit K := diagonal fun _ ↦ A 0 0
  have hD : D.PosDef := posDef_diagonal_iff.2 fun _ ↦ h₀
  let _ : Invertible D := invertibleOfIsUnitDet D (by simpa [D] using h₀.ne')
  have hblock : A.submatrix e e = Matrix.fromBlocks (A.submatrix Fin.succ Fin.succ)
      (of fun i _ ↦ A i.succ 0) (of fun i (_ : Unit) ↦ A i.succ 0)ᴴ D := by
    ext (i | i) (j | j) <;> simp [e, D, hA.apply]
  rw [and_iff_right h₀, ← posDef_submatrix_equiv e, hblock, posDef_fromBlocks₂₂_iff _ _ hD]
  refine Eq.to_iff (congrArg PosDef ?_)
  ext i j
  simp [D, Matrix.mul_apply, hA.apply, div_eq_mul_inv, mul_right_comm]

end Matrix
