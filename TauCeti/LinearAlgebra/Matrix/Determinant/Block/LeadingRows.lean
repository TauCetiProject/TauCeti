/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Data.Matrix.Block
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Cast

/-!
# Minors of arrays with a leading identity block

In an array `Matrix.fromBlocksOne q Y`, a minor on the initial columns is zero if any selected
identity column is missing its matching row. If the rows include the entire identity block
first, the minor reduces to the minor of `Y` on the remaining rows and initial columns.
The initial square minors lying entirely in the identity block evaluate to one.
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

/-- An initial square minor of `diag(1, Y)` is one if the minor is contained in the
identity block. -/
theorem det_submatrix_fromBlocksOne_eq_one_of_le (Y : Matrix (Fin m) (Fin n) R) (hq : h ≤ q) :
    ((fromBlocksOne q Y).submatrix (Fin.castLE (hq.trans (Nat.le_add_right q m)))
      (Fin.castLE (hq.trans (Nat.le_add_right q n)))).det = 1 := by
  have he (k : ℕ) (i : Fin h) : Fin.castLE (hq.trans (Nat.le_add_right q k)) i =
      Fin.castAdd k (Fin.castLE hq i) := Fin.ext (by simp)
  have hsub : (fromBlocksOne q Y).submatrix (Fin.castLE (hq.trans (Nat.le_add_right q m)))
      (Fin.castLE (hq.trans (Nat.le_add_right q n))) = 1 := by
    ext i j
    simp [he, Matrix.one_apply]
  rw [hsub, det_one]

/-- Keeping the entire identity block and then rows of `Y` gives exactly the minor on those
rows and the corresponding initial columns of `Y`. -/
theorem det_submatrix_fromBlocksOne_append (Y : Matrix (Fin m) (Fin n) R)
    (r : Fin h → Fin m) (hh : h ≤ n) :
    ((fromBlocksOne q Y).submatrix (Fin.append (Fin.castAdd m) (Fin.natAdd q ∘ r))
      (Fin.castLE (Nat.add_le_add_left hh q))).det = (Y.submatrix r (Fin.castLE hh)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv]
  have hsub : ((fromBlocksOne q Y).submatrix (Fin.append (Fin.castAdd m) (Fin.natAdd q ∘ r))
      (Fin.castLE (Nat.add_le_add_left hh q))).submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 (Y.submatrix r (Fin.castLE hh)) := by
    have hc (i : Fin q) : Fin.castLE (Nat.add_le_add_left hh q) (Fin.castAdd h i) =
        Fin.castAdd n i := Fin.ext (by simp)
    have hd (i : Fin h) : Fin.castLE (Nat.add_le_add_left hh q) (Fin.natAdd q i) =
        Fin.natAdd q (Fin.castLE hh i) := Fin.ext (by simp)
    ext (i | i) (j | j) <;> simp [submatrix_apply, hc, hd]
  rw [hsub, det_fromBlocks_zero₂₁, det_one, one_mul]

end Matrix
