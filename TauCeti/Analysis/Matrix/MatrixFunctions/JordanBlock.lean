/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Jordan blocks

`Matrix.jordanBlock` puts a constant on the diagonal of `TauCeti.superdiagonalShift`.
`Matrix.jordanBlock_apply` gives its entries, and `Matrix.jordanBlock_diagonal` and
`Matrix.jordanBlock_superdiagonal` describe the two distinguished diagonals.
-/

public section

namespace Matrix

variable {R : Type*} [Zero R] [One R]

/-- The order-`k` Jordan block with `μ` on the diagonal, `1` on the first superdiagonal,
and `0` elsewhere. See Higham, *Functions of Matrices: Theory and Computation*, (1.4). -/
def jordanBlock (k : ℕ) (μ : R) : Matrix (Fin k) (Fin k) R :=
  of fun i j => if i = j then μ else TauCeti.superdiagonalShift k i j

/-- An entry of `jordanBlock k μ` is `μ` on the diagonal, `1` on the first superdiagonal,
and `0` elsewhere. -/
@[simp low]
theorem jordanBlock_apply {k : ℕ} (μ : R) (i j : Fin k) :
    jordanBlock k μ i j = if i = j then μ else if (j : ℕ) = i + 1 then 1 else 0 := by
  rw [jordanBlock, of_apply, TauCeti.superdiagonalShift_apply]

/-- Every diagonal entry of `jordanBlock k μ` is `μ`. -/
@[simp]
theorem jordanBlock_diagonal {k : ℕ} (μ : R) (i : Fin k) : jordanBlock k μ i i = μ := by
  rw [jordanBlock_apply, ite_eq_left rfl]

/-- Every first-superdiagonal entry of `jordanBlock (k + 1) μ` is `1`. -/
@[simp]
theorem jordanBlock_superdiagonal {k : ℕ} (μ : R) (i : Fin k) :
    jordanBlock (k + 1) μ i.castSucc i.succ = 1 := by
  have h : i.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr le_rfl
  simp only [jordanBlock_apply, h.ne, ite_false, Fin.val_succ, Fin.val_castSucc, ite_true]

end Matrix
