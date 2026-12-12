/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Data.Matrix.Block
import TauCeti.Data.Fin.Cast

/-!
# Vanishing minors of arrays with a leading identity block

In an array `Matrix.fromBlocksOne q Y`, a minor on the initial columns is zero if any selected
identity column is missing its matching row.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {q m n h : ℕ}

/-- An initial-column minor of `diag(1, Y)` vanishes if one of its columns in the identity
block has no matching row. -/
theorem det_submatrix_fromBlocksOne_eq_zero (Y : Matrix (Fin m) (Fin n) R)
    (r : Fin h → Fin (q + m)) (hh : h ≤ q + n) (j : Fin h) (hj : (j : ℕ) < q)
    (hr : ∀ i, (r i : ℕ) ≠ j) :
    ((fromBlocksOne q Y).submatrix r (Fin.castLE hh)).det = 0 := by
  apply det_eq_zero_of_column_eq_zero j
  intro i
  let b : Fin q := ⟨j, hj⟩
  have hb : (Fin.castLE hh j) = Fin.castAdd n b := Fin.castLE_eq_castAdd hh b j.isLt
  have hne : r i ≠ Fin.castAdd m b := fun he ↦ hr i (by
    rw [he, Fin.val_castAdd])
  simp only [submatrix_apply, hb, fromBlocksOne_apply_castAdd, ite_eq_right hne]

end Matrix
