/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Minors of arrays with a leading identity block

In an array `diag(1, Y)`, a minor on the initial columns is zero if any selected identity
column is missing its matching row. If the rows include the entire identity block, the
minor is the minor of `Y` on the remaining rows and initial columns. Minors lying entirely
in the identity block evaluate to one.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {q m n h : ℕ}

/-- An initial-column minor of `diag(1, Y)` vanishes if one of its columns in the identity
block has no matching row. -/
theorem det_submatrix_reindex_fromBlocks_one_eq_zero (Y : Matrix (Fin m) (Fin n) R)
    (r : Fin h → Fin (q + m)) (hh : h ≤ q + n) (j : Fin h) (hj : (j : ℕ) < q)
    (hr : ∀ i, (r i : ℕ) ≠ j) :
    (submatrix (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 Y)) r (Fin.castLE hh)).det = 0 := by
  apply det_eq_zero_of_column_eq_zero j
  intro i
  have hj' : Fin.castLE hh j = Fin.castAdd n (⟨j, hj⟩ : Fin q) := Fin.ext rfl
  rw [submatrix_apply, hj', reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd]
  rcases hs : finSumFinEquiv.symm (r i) with a | a
  · have he : finSumFinEquiv (Sum.inl a : Fin q ⊕ Fin m) = r i := by
      rw [← hs, Equiv.apply_symm_apply]
    have hne : a ≠ (⟨j, hj⟩ : Fin q) := by
      intro ha
      exact hr i (by rw [← he, ha]; rfl)
    simp [hne]
  · simp

/-- The initial square minor of an array with a leading identity block is one if the
minor is contained in the identity block. -/
theorem det_submatrix_reindex_fromBlocks_one_of_le (Y : Matrix (Fin m) (Fin n) R)
    (hq : h ≤ q) :
    (submatrix (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 Y))
      (Fin.castLE (show h ≤ q + m by omega))
        (Fin.castLE (show h ≤ q + n by omega))).det = 1 := by
  have he (k : ℕ) : (Fin.castLE (show h ≤ q + k by omega) : Fin h → Fin (q + k)) =
      fun i ↦ finSumFinEquiv (Sum.inl (Fin.castLE hq i) : Fin q ⊕ Fin k) := by
    funext i
    exact Fin.ext rfl
  rw [he m, he n]
  have heq : (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 Y)).submatrix
      (fun i ↦ finSumFinEquiv (Sum.inl (Fin.castLE hq i) : Fin q ⊕ Fin m))
      (fun i ↦ finSumFinEquiv (Sum.inl (Fin.castLE hq i) : Fin q ⊕ Fin n)) = 1 := by
    ext i j
    simp [reindex_apply, submatrix_apply, Matrix.one_apply]
  rw [heq, det_one]

/-- Keeping the entire identity block and then rows of `Y` gives exactly the minor on those
rows and the corresponding initial columns of `Y`. -/
theorem det_submatrix_reindex_fromBlocks_one_append (Y : Matrix (Fin m) (Fin n) R)
    (r : Fin h → Fin m) (hh : h ≤ n) :
    (submatrix (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 Y))
      (Fin.append (Fin.castAdd m) (Fin.natAdd q ∘ r))
        (Fin.castLE (Nat.add_le_add_left hh q))).det =
      (Y.submatrix r (Fin.castLE hh)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv]
  have heq : (submatrix (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 Y))
      (Fin.append (Fin.castAdd m) (Fin.natAdd q ∘ r))
      (Fin.castLE (Nat.add_le_add_left hh q))).submatrix
      finSumFinEquiv finSumFinEquiv =
      fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 (Y.submatrix r (Fin.castLE hh)) := by
    have hc (i : Fin q) : Fin.castLE (Nat.add_le_add_left hh q) (Fin.castAdd h i) =
        Fin.castAdd n i := Fin.ext rfl
    have hd (i : Fin h) : Fin.castLE (Nat.add_le_add_left hh q) (Fin.natAdd q i) =
        Fin.natAdd q (Fin.castLE hh i) := Fin.ext rfl
    ext (i | i) (j | j) <;> simp [submatrix_apply, reindex_apply, hc, hd]
  rw [heq, det_fromBlocks_zero₂₁, det_one, one_mul]

end Matrix
