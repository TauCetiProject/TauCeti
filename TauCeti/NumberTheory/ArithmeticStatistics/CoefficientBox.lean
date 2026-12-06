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

`TauCeti.ArithmeticStatistics.coefficientBox` consists of integer coefficient vectors of height
at most `B`, where height is the maximum absolute coordinate
(`TauCeti.ArithmeticStatistics.mem_coefficientBox_iff_sup_natAbs_le`). The boxes grow with the
cutoff (`TauCeti.ArithmeticStatistics.coefficientBox_mono`), and their exact size `(2 * B + 1) ^ m`
(`TauCeti.ArithmeticStatistics.card_coefficientBox`) is a basic input for counting polynomials
or forms of bounded height.
-/

public section

namespace TauCeti.ArithmeticStatistics

/-- The box of `m` integer coefficients in the inclusive interval `[-B, B]`. -/
def coefficientBox (m B : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(B : ℤ)) B

/-- A vector lies in the box exactly when every coordinate has absolute value at most `B`. -/
@[simp]
theorem mem_coefficientBox {m B : ℕ} {a : Fin m → ℤ} :
    a ∈ coefficientBox m B ↔ ∀ i, (a i).natAbs ≤ B := by
  have hcoord (i : Fin m) : a i ∈ Finset.Icc (-(B : ℤ)) B ↔ (a i).natAbs ≤ B := by
    rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]
  rw [coefficientBox, Fintype.mem_piFinset]
  exact forall_congr' hcoord

-- Not `@[simp]`: `Finset.sup_le_iff` simplifies the height bound to the coordinatewise
-- bound given by `mem_coefficientBox`.
/-- Membership in the inclusive box is equivalent to the maximum absolute coefficient being at
most `B`. The maximum for the empty vector is `0`. -/
theorem mem_coefficientBox_iff_sup_natAbs_le {m B : ℕ} {a : Fin m → ℤ} :
    a ∈ coefficientBox m B ↔ (Finset.univ.sup fun i ↦ (a i).natAbs) ≤ B := by
  simp only [mem_coefficientBox, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Increasing the cutoff enlarges the coefficient box at fixed dimension. -/
theorem coefficientBox_mono {m B B' : ℕ} (h : B ≤ B') :
    coefficientBox m B ⊆ coefficientBox m B' := by
  intro a ha
  exact mem_coefficientBox.mpr fun i ↦ (mem_coefficientBox.mp ha i).trans h

/-- There are `(2 * B + 1) ^ m` vectors of `m` integer coefficients in the inclusive box. -/
@[simp]
theorem card_coefficientBox (m B : ℕ) : (coefficientBox m B).card = (2 * B + 1) ^ m := by
  rw [coefficientBox, Fintype.card_piFinset_const, Int.card_Icc_neg_natCast_natCast]

end TauCeti.ArithmeticStatistics
