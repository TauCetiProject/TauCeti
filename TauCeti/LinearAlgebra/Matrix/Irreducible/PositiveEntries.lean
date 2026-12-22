/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Primitivity depends only on the positions of the positive entries

The positive entries of a power of an entrywise nonnegative square matrix are determined by the
positions of the positive entries of the matrix (`Matrix.pow_apply_pos_congr`). Hence two such
matrices with the same positive entries are primitive together (`Matrix.isPrimitive_congr`). This
applies for instance to a weighted adjacency matrix and the adjacency matrix of the same graph.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [LinearOrder R]
  [IsStrictOrderedRing R] {A B : Matrix n n R}

/-- If two entrywise nonnegative matrices have the same positive entries, then so do their
powers. -/
theorem pow_apply_pos_congr (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, 0 < A i j ↔ 0 < B i j) (k : ℕ) (i j : n) :
    0 < (A ^ k) i j ↔ 0 < (B ^ k) i j := by
  have hpos {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a * b ↔ 0 < a ∧ 0 < b :=
    ⟨fun hab ↦ ⟨pos_of_mul_pos_left hab hb, pos_of_mul_pos_right hab ha⟩, fun h ↦ mul_pos h.1 h.2⟩
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg fun l _ ↦ mul_nonneg (pow_apply_nonneg hA k i l) (hA l j),
      Finset.sum_pos_iff_of_nonneg fun l _ ↦ mul_nonneg (pow_apply_nonneg hB k i l) (hB l j)]
    simp only [hpos (pow_apply_nonneg hA k i _) (hA _ j), hpos (pow_apply_nonneg hB k i _) (hB _ j),
      ih, h]

/-- Two entrywise nonnegative matrices with the same positive entries are primitive together. -/
theorem isPrimitive_congr (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, 0 < A i j ↔ 0 < B i j) : A.IsPrimitive ↔ B.IsPrimitive := by
  simp only [isPrimitive_iff, hA, hB, pow_apply_pos_congr hA hB h, implies_true, true_and]

end Matrix
