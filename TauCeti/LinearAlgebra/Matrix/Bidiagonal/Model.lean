/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Bidiagonal

/-!
# The lower bidiagonal matrix of a sequence of pairs

A sequence `q = ((x₀, y₀), …, (xₙ₋₁, yₙ₋₁))` of pairs gives the square lower bidiagonal matrix with
diagonal `x₀, …, xₙ₋₁` and subdiagonal `y₀, …, yₙ₋₂`. Its transpose is upper bidiagonal in the sense
of `Matrix.IsUpperBidiagonal`. The last parameter `yₙ₋₁` is not used. With it, deleting the first
row and column of the matrix passes to the tail of `q`, which suits recursion on the size.

## Main definitions

* `TauCeti.bidiagonalModel`: the lower bidiagonal matrix of a sequence of pairs.

## Main results

* `TauCeti.isUpperBidiagonal_transpose_bidiagonalModel`: its transpose is upper bidiagonal.
* `TauCeti.bidiagonalModel_submatrix_succ`: deleting the first row and column gives the matrix of
  the tail of the parameters.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Zero R] {n : ℕ}

/-- The lower bidiagonal matrix with the diagonal `(q 0).1, …, (q (n - 1)).1` and the subdiagonal
entries `(q 0).2, …, (q (n - 2)).2`, where `(q k).2` is the entry at `(k + 1, k)`. The last
subdiagonal parameter `(q (n - 1)).2` is not used; it makes the parameters of the matrix without its
first row and column the tail of `q`. -/
def bidiagonalModel (q : Fin n → R × R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if i = j then (q i).1 else if (i : ℕ) = j + 1 then (q j).2 else 0

/-- The entries of `TauCeti.bidiagonalModel`. -/
theorem bidiagonalModel_apply (q : Fin n → R × R) (i j : Fin n) :
    bidiagonalModel q i j =
      if i = j then (q i).1 else if (i : ℕ) = j + 1 then (q j).2 else 0 :=
  (rfl)

/-- The transpose of `TauCeti.bidiagonalModel` is upper bidiagonal. -/
theorem isUpperBidiagonal_transpose_bidiagonalModel (q : Fin n → R × R) :
    (bidiagonalModel q)ᵀ.IsUpperBidiagonal := by
  refine isUpperBidiagonal_def.2 fun i j hij ↦ ?_
  rw [transpose_apply, bidiagonalModel_apply] at hij
  grind

/-- Deleting the first row and column gives the bidiagonal matrix of the tail of the parameters. -/
@[simp]
theorem bidiagonalModel_submatrix_succ (q : Fin (n + 1) → R × R) :
    (bidiagonalModel q).submatrix Fin.succ Fin.succ = bidiagonalModel fun i ↦ q i.succ := by
  ext i j
  simp [bidiagonalModel_apply]

/-- With zero subdiagonal entries, the bidiagonal matrix is the diagonal matrix. -/
@[simp]
theorem bidiagonalModel_prodMk_zero (x : Fin n → R) :
    bidiagonalModel (fun i ↦ (x i, 0)) = diagonal x := by
  ext i j
  simp [bidiagonalModel_apply, diagonal_apply]

end TauCeti
