/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Signature
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Ranks and matrix counts in the theta-lift grids

The ordinary and enlarged grids have different block lengths. The enlarged terminal node
bounds the ranks of both grids, including the off-diagonal nodes. This controls the number
of finite matrix data in an edge move, and the number of columns to sum in a line Fourier
transform. The grid conventions and the rank bound `2 * nₘ` are those of `New.Data.gridSpace`
in `New/Determinant/AuxiliaryForms/PathData.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
The arithmetic progression of the ranks along a row is `New.Data.card_gridIndex_add_card_gridIndex`
in `src/New/Determinant/Chain/ChainNorms.lean` of leanprover-community/riemann-hypothesis (commit
`bc0e48a9c6`).
-/

public section

namespace TauCeti.ThetaLift

/-- The rank of a grid node is the size of its stem plus the sizes of its two block families. -/
theorem card_gridIndex (enlarged : Bool) (r t i j : ℕ) :
    Nat.card (GridIndex enlarged r t i j) =
      (r + enlarged.toNat) + (i * (t + enlarged.toNat) + j * (t - enlarged.toNat)) := by
  simp [GridIndex, Nat.card_eq_fintype_card]

/-- Moving one step along a column of either grid increases the rank by `t + enlarged.toNat`. -/
theorem card_gridIndex_succ_left (enlarged : Bool) (r t i j : ℕ) :
    Nat.card (GridIndex enlarged r t (i + 1) j) =
      Nat.card (GridIndex enlarged r t i j) + (t + enlarged.toNat) := by
  simp only [card_gridIndex]
  ring

/-- Along a column of either grid, the ranks are strictly increasing whenever the column step
`t + enlarged.toNat` is positive. -/
theorem strictMono_card_gridIndex_left (enlarged : Bool) (r t j : ℕ)
    (ht : 0 < t + enlarged.toNat) :
    StrictMono fun i ↦ Nat.card (GridIndex enlarged r t i j) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [card_gridIndex_succ_left]
    omega

/-- Along a row of either grid, the ranks form an arithmetic progression. -/
theorem card_gridIndex_add_card_gridIndex (enlarged : Bool) (r t i j : ℕ) :
    Nat.card (GridIndex enlarged r t i j) + Nat.card (GridIndex enlarged r t i (j + 1 + 1)) =
      2 * Nat.card (GridIndex enlarged r t i (j + 1)) := by
  simp only [card_gridIndex]
  ring

/-- In either grid, the rank of a node with both indices at most `m` is bounded by the rank
of the enlarged node at `(m, m)`. This includes the case of zero block length. -/
theorem card_gridIndex_le {enlarged : Bool} {r t i j m : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    Nat.card (GridIndex enlarged r t i j) ≤ Nat.card (GridIndex true r t m m) := by
  rw [card_gridIndex, card_gridIndex]
  calc
    _ ≤ (r + enlarged.toNat) + (m * (t + enlarged.toNat) + m * (t - enlarged.toNat)) := by
      gcongr
    _ ≤ _ := by
      cases enlarged
      · simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Nat.sub_zero, ← Nat.mul_add]
        gcongr ?_ + m * ?_ <;> omega
      · exact le_rfl

/-- The enlarged terminal node has rank `r + 1 + 2mt` when `t` is positive. -/
theorem card_gridIndex_true_diag {r t m : ℕ} (ht : 0 < t) :
    Nat.card (GridIndex true r t m m) = r + 1 + 2 * m * t := by
  rw [card_gridIndex, Bool.toNat_true, ← Nat.mul_add]
  have h : t + 1 + (t - 1) = 2 * t := by omega
  rw [h]
  ring

/-- On the diagonal, the enlarged node has rank one more than the ordinary node when `t` is
positive. -/
theorem card_gridIndex_true_diag_eq_false_add_one {r t j : ℕ} (ht : 0 < t) :
    Nat.card (GridIndex true r t j j) = Nat.card (GridIndex false r t j j) + 1 := by
  rw [card_gridIndex_true_diag ht, card_gridIndex]
  simp only [Bool.toNat_false, Nat.add_zero, Nat.sub_zero]
  ring

/-- Every node in either grid has rank at most `2 * (k + m * (t + 1))` when the enlarged stem
has rank at most `2 * k + m`. In particular this applies when `r + 1 = k + m`, so the bound is
twice the terminal rank of the source chain. -/
theorem card_gridIndex_le_two_mul {enlarged : Bool} {r t i j k m : ℕ}
    (hr : r + 1 ≤ 2 * k + m) (hi : i ≤ m) (hj : j ≤ m) :
    Nat.card (GridIndex enlarged r t i j) ≤ 2 * (k + m * (t + 1)) := by
  apply (card_gridIndex_le hi hj).trans
  rw [card_gridIndex, Bool.toNat_true]
  nlinarith [Nat.mul_le_mul_left m (Nat.sub_le t 1)]

/-- The number of rectangular matrix data between two nodes of either grid is bounded by the
residue cardinality raised to the square of twice the terminal rank of the source chain. The
row and column grids need not agree. -/
theorem card_matrix_gridIndex_le {R : Type*} [Finite R] [Nonempty R]
    {z z' : Bool} {r t i j i' j' k m : ℕ}
    (hr : r + 1 ≤ 2 * k + m) (hi : i ≤ m) (hj : j ≤ m) (hi' : i' ≤ m) (hj' : j' ≤ m) :
    Nat.card (Matrix (GridIndex z r t i j) (GridIndex z' r t i' j') R) ≤
      Nat.card R ^ (2 * (k + m * (t + 1))) ^ 2 := by
  rw [Matrix.card_matrix, pow_two (2 * (k + m * (t + 1)))]
  exact Nat.pow_le_pow_right Nat.card_pos
    (Nat.mul_le_mul (card_gridIndex_le_two_mul hr hi' hj')
      (card_gridIndex_le_two_mul hr hi hj))

/-- For column data, the exponent in the uniform matrix count is just twice the terminal rank,
not its square. This is the count used when a turn introduces one column variable. -/
theorem card_fun_gridIndex_le {R : Type*} [Finite R] [Nonempty R]
    {z : Bool} {r t i j k m : ℕ} (hr : r + 1 ≤ 2 * k + m) (hi : i ≤ m) (hj : j ≤ m) :
    Nat.card (GridIndex z r t i j → R) ≤ Nat.card R ^ (2 * (k + m * (t + 1))) := by
  rw [Nat.card_fun]
  exact Nat.pow_le_pow_right Nat.card_pos (card_gridIndex_le_two_mul hr hi hj)

end TauCeti.ThetaLift
