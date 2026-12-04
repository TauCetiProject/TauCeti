/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.Data.Int.Interval

/-!
# Inclusive integer coefficient boxes

`ArithmeticStatisticsPartI.coefficientBox` bounds each integer coordinate by the same cutoff.
`ArithmeticStatisticsPartI.coefficientBox_iff` identifies the box with the sublevel set of the
maximum coordinate absolute value, and `ArithmeticStatisticsPartI.card_coefficientBox` counts
it using `Fintype.card_piFinset_const` and `Int.card_Icc_neg_natCast_natCast`.
-/

public section

namespace ArithmeticStatisticsPartI

/-- The box of `m` integer coefficients in the inclusive interval `[-B, B]`. -/
def coefficientBox (m B : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(B : ℤ)) B

-- Not a simp rule: `coefficientBox_iff` gives the canonical simp form for membership.
/-- A vector lies in the box exactly when every coordinate has absolute value at most `B`. -/
theorem mem_coefficientBox {m B : ℕ} {a : Fin m → ℤ} :
    a ∈ coefficientBox m B ↔ ∀ i, (a i).natAbs ≤ B := by
  have hcoord (i : Fin m) : a i ∈ Finset.Icc (-(B : ℤ)) B ↔ (a i).natAbs ≤ B := by
    rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]
  rw [coefficientBox, Fintype.mem_piFinset]
  exact forall_congr' hcoord

/-- Membership in the inclusive box is equivalent to the maximum absolute coefficient being at
most `B`. The maximum for the empty vector is `0`. -/
@[simp]
theorem coefficientBox_iff {m B : ℕ} {a : Fin m → ℤ} :
    a ∈ coefficientBox m B ↔ (Finset.univ.sup fun i ↦ (a i).natAbs) ≤ B := by
  simp only [mem_coefficientBox, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- There are `(2 * B + 1) ^ m` vectors of `m` integer coefficients in the inclusive box. -/
@[simp]
theorem card_coefficientBox (m B : ℕ) : (coefficientBox m B).card = (2 * B + 1) ^ m := by
  rw [coefficientBox, Fintype.card_piFinset_const, Int.card_Icc_neg_natCast_natCast]

end ArithmeticStatisticsPartI
