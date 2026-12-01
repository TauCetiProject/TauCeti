/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import Mathlib.Tactic.Ring

/-!
# Column blocks of a theta-lift diagram

The distinguished block consists of the extra height-one columns. The remaining blocks are
indexed by the initial rank and the preceding steps. When `1 < k`, every ordinary block has
height greater than one, so marking a place by deleting its distinguished block removes all
height-one columns. At `k = 1`, the initial ordinary block can also contain height-one columns.

The column data correspond to `New.Data.columnCount` in `New/UpperBound/Objects/Weights.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open Finset

namespace TauCeti.ThetaLift

/-- The height of the ordinary column block indexed by `i` at step `j`. -/
def jetColumnHeight (k step : ℕ) {j : ℕ} (i : Fin (j + 1)) : ℕ := k + i * step

/-- The ordinary block with index `i` has height `k + i * step`. -/
@[simp] theorem jetColumnHeight_apply (k step : ℕ) {j : ℕ} (i : Fin (j + 1)) :
    jetColumnHeight k step i = k + i * step := (rfl)

/-- Column multiplicities for a lift diagram. `none` denotes the distinguished height-one
block, absent at rank zero. `some i` denotes the ordinary block at height `k + i * step`,
which is empty if that height is zero. -/
def jetColumnCount {j : ℕ} (k step aτ κ g : ℕ) : Option (Fin (j + 1)) → ℕ
  | none => if 0 < k + j * step then aτ else 0
  | some i => if 0 < jetColumnHeight k step i then
      (if i.val = 0 then κ + 3 * g - (k + step) / 2 else 2 * g - step) else 0

/-- The distinguished block has the prescribed long-row multiplicity when the rank is positive. -/
@[simp] theorem jetColumnCount_none {j : ℕ} (k step aτ κ g : ℕ) :
    jetColumnCount (j := j) k step aτ κ g none = if 0 < k + j * step then aτ else 0 := (rfl)

/-- The two kinds of ordinary block, with zero multiplicity at height zero. -/
theorem jetColumnCount_some {j : ℕ} (k step aτ κ g : ℕ) (h : Fin (j + 1)) :
    jetColumnCount k step aτ κ g (some h) = if 0 < jetColumnHeight k step h then
      (if h.val = 0 then κ + 3 * g - (k + step) / 2 else 2 * g - step) else 0 := (rfl)

/-- Summing the blocks above a row recovers the row of the lift diagram. -/
theorem rowLen_liftDiagram_eq_sum_jetColumnCount {k step j aτ κ g : ℕ}
    (i : Fin (k + j * step)) :
    (liftDiagram k step j aτ κ g).rowLen i =
      (if (i : ℕ) = 0 then jetColumnCount (j := j) k step aτ κ g none else 0) +
        ∑ h : Fin (j + 1), if (i : ℕ) < jetColumnHeight k step h
          then jetColumnCount k step aτ κ g (some h) else 0 := by
  have hrank := (Nat.zero_le (i : ℕ)).trans_lt i.isLt
  have hpos (h : Fin (j + 1)) :
      ((i : ℕ) < jetColumnHeight k step h ∧ 0 < jetColumnHeight k step h) ↔
        (i : ℕ) < jetColumnHeight k step h :=
    and_iff_left_of_imp ((Nat.zero_le (i : ℕ)).trans_lt ·)
  simp only [jetColumnCount_none, hrank, ite_true, jetColumnCount_some, ← ite_and, hpos]
  rw [rowLen_liftDiagram, Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range]
  simp only [jetColumnHeight_apply, Fin.val_zero, zero_mul, add_zero,
    ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, ← add_assoc]

/-- There are at most `κ + (2j + 3)g` columns outside the distinguished block. -/
theorem sum_jetColumnCount_le {j : ℕ} (k step aτ κ g : ℕ) :
    ∑ i : Fin (j + 1), jetColumnCount k step aτ κ g (some i) ≤ κ + (2 * j + 3) * g := by
  calc
    _ ≤ ∑ i : Fin (j + 1), if i.val = 0 then κ + 3 * g else 2 * g := sum_le_sum fun i _ ↦ by
      rw [jetColumnCount_some]
      split_ifs <;> first | exact Nat.sub_le .. | exact Nat.zero_le _
    _ = κ + 3 * g + j * (2 * g) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false,
        sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    _ = _ := by ring

/-- Ordinary blocks have heights at most the rank at that step. -/
theorem jetColumnHeight_le {j : ℕ} (k step : ℕ) (i : Fin (j + 1)) :
    jetColumnHeight k step i ≤ k + j * step :=
  Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.le_of_lt_succ i.isLt)) k

end TauCeti.ThetaLift
