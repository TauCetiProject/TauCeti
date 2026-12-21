/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
import Mathlib.Tactic.Ring

/-!
# Row lengths of theta-lift diagrams

At a single place a lift diagram has an extra block of height-one columns, a block of
height `k`, and one higher block per preceding step. The row estimates separate the
base weight and the extra first-row columns from the columns added by the weight gaps.
This separation is used to compare logarithmic jet costs with the cost at the base weights.

## Provenance

The initial row and recursion follow `New.Data.liftDiagram_zero` and
`New.Data.liftDiagram_succ` in [ShortProof].
The prescribed blocks and row allowance are those of `New.Data.liftDiagram` and
`New.Data.diagramWeight_le_rowMainLength_add_rowSlack` in the two files below.

## References

* [ShortProof]: [grh-lean](https://github.com/lsernau/grh-lean), commit `72fead1`,
  `grh/src/New/UpperBound/Objects/Weights.lean` and `grh/src/New/UpperBound/Size/Estimates.lean`.
-/

public section

open Finset

namespace TauCeti.ThetaLift

/-- At step `j`, the diagram at a place with base weight `κ` and `aτ` extra columns of height one.
The half-gap is `g` and the rank increases by `step` at each lift. There are `κ + 3g − (k + step)/2`
columns of height `k` and `2g − step` columns of each height `k + (u + 1) * step`, `u < j`.
Only the first `k + j * step` rows are used. -/
def liftDiagram (k step j aτ κ g : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (n := k + j * step) (fun i ↦
    (if (i : ℕ) = 0 then aτ else 0) +
    (if (i : ℕ) < k then κ + 3 * g - (k + step) / 2 else 0) +
    ∑ u ∈ range j, if (i : ℕ) < k + (u + 1) * step then 2 * g - step else 0) (by
      intro i i' hii'
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (sum_le_sum fun u _ ↦ ?_) <;>
        split_ifs <;> omega)

/-- A row receives the multiplicity of each block whose height is greater than the row index. -/
@[simp] theorem rowLen_liftDiagram (k step j aτ κ g : ℕ) (i : Fin (k + j * step)) :
    (liftDiagram k step j aτ κ g).rowLen i =
      (if (i : ℕ) = 0 then aτ else 0) +
      (if (i : ℕ) < k then κ + 3 * g - (k + step) / 2 else 0) +
      ∑ u ∈ range j, if (i : ℕ) < k + (u + 1) * step then 2 * g - step else 0 := by
  unfold liftDiagram
  exact YoungDiagram.rowLen_ofRowLensFin _ _ i

/-- There are no nonempty rows beyond the rank at step `j`. -/
@[simp] theorem rowLen_liftDiagram_eq_zero {k step j i : ℕ} (hi : k + j * step ≤ i)
    (aτ κ g : ℕ) : (liftDiagram k step j aτ κ g).rowLen i = 0 := by
  unfold liftDiagram
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Recover a row from column multiplicities indexed by height. The upper endpoint includes
columns of full height, which still contribute to the diagram even though they can be
recorded as a determinant shift in a highest weight. Only multiplicities contributing to
this row need to agree with the prescribed blocks. -/
theorem rowLen_liftDiagram_eq_sum_Ioc {k step j aτ κ g : ℕ} (i : Fin (k + j * step))
    {c : ℕ → ℕ} (hc : ∀ h ∈ Ioc (i : ℕ) (k + j * step), c h =
      (if h = 1 then aτ else 0) +
      (if h = k then κ + 3 * g - (k + step) / 2 else 0) +
      ∑ u ∈ range j, if h = k + (u + 1) * step then 2 * g - step else 0) :
    (liftDiagram k step j aτ κ g).rowLen i = ∑ h ∈ Ioc (i : ℕ) (k + j * step), c h := by
  rw [rowLen_liftDiagram, sum_congr rfl hc, sum_add_distrib, sum_add_distrib,
    sum_comm (s := Ioc (i : ℕ) (k + j * step)) (t := range j)]
  simp only [sum_ite_eq', mem_Ioc]
  have h₁ : ((i : ℕ) < 1 ∧ 1 ≤ k + j * step) ↔ (i : ℕ) = 0 := by
    have := i.isLt
    omega
  simp only [h₁, and_iff_left (Nat.le_add_right k (j * step))]
  congr 1
  refine sum_congr rfl fun u hu ↦ ?_
  have hle := Nat.mul_le_mul_right step (Nat.succ_le_of_lt (mem_range.mp hu))
  simp only [and_iff_left (Nat.add_le_add_left hle k)]

/-- Besides its base weight and height-one columns, a row contains at most `2j + 3`
half-gaps' worth of columns: two half-gaps per higher block and three at the initial rank. -/
theorem rowLen_liftDiagram_le {k step j aτ κ g : ℕ} (i : Fin (k + j * step)) :
    (liftDiagram k step j aτ κ g).rowLen i ≤
      (if (i : ℕ) = 0 then aτ else 0) + (if (i : ℕ) < k then κ else 0) + (2 * j + 3) * g := by
  rw [rowLen_liftDiagram]
  have hfirst : (if (i : ℕ) < k then κ + 3 * g - (k + step) / 2 else 0) ≤
      (if (i : ℕ) < k then κ else 0) + 3 * g := by split_ifs <;> omega
  have htail : (∑ u ∈ range j, if (i : ℕ) < k + (u + 1) * step then 2 * g - step else 0) ≤
      j * (2 * g) := by
    calc
      _ ≤ ∑ _u ∈ range j, 2 * g := sum_le_sum fun u _ ↦ by split_ifs <;> omega
      _ = _ := by simp
  have hgap : 3 * g + j * (2 * g) = (2 * j + 3) * g := by ring
  omega

/-- At cutoffs `x ≤ x₁`, the row allowance is `g²` away from row zero and
`b + xb/x₁ + g²` at row zero. The base length plus allowance is at most `2xb` in every row.
The base length is `aτ` in the first row, `κ` in the other rows below `k`, and zero above. -/
theorem rowLen_liftDiagram_le_row_budget {k step j aτ κ g x x₁ b : ℕ}
    (hg : (2 * j + 3) * g ≤ g ^ 2) (hgb : g ^ 2 ≤ b) (hx : 3 ≤ x) (hxx₁ : x ≤ x₁)
    (haτ : aτ ≤ x * b) (hκ : κ ≤ b) (i : Fin (k + j * step)) :
    let μ := if (i : ℕ) = 0 then aτ else if (i : ℕ) < k then κ else 0
    let σ := (if (i : ℕ) = 0 then b + x * b / x₁ else 0) + g ^ 2
    (liftDiagram k step j aτ κ g).rowLen i ≤ μ + σ ∧ μ + σ ≤ 2 * (x * b) := by
  dsimp only
  have hrow := rowLen_liftDiagram_le (aτ := aτ) (κ := κ) (g := g) i
  have hshort : x * b / x₁ ≤ b := Nat.div_le_of_le_mul (Nat.mul_le_mul_right b hxx₁)
  have ha : 3 * b ≤ x * b := Nat.mul_le_mul_right b hx
  by_cases hi : (i : ℕ) = 0
  · have hbase : (if (i : ℕ) < k then κ else 0) ≤ b := by split_ifs <;> omega
    simp only [hi, ite_true] at hrow ⊢
    rw [hi] at hbase
    have hbase' := hbase.trans (Nat.le_add_right b (x * b / x₁))
    omega
  · by_cases hk : (i : ℕ) < k <;>
      simp only [hi, hk, ite_true, ite_false] at hrow ⊢ <;> omega

/-- At the first lift the initial weight supported in row zero is shifted by the
first lift weight minus half the new rank. -/
theorem rowLen_liftDiagram_initial {k step i κ g : ℕ} (hi : i < k)
    (hw : (k + step) / 2 ≤ κ + 3 * g) (aτ : ℕ) :
    ((liftDiagram k step 0 aτ κ g).rowLen i : ℤ) =
      (if i = 0 then (aτ : ℤ) else 0) + (κ + 3 * (g : ℤ) - ((k + step) / 2 : ℕ)) := by
  rw [rowLen_liftDiagram k step 0 aτ κ g ⟨i, by simpa using hi⟩]
  simp [hi, Nat.cast_sub hw, apply_ite Nat.cast]

/-- Each step adds a full block to the previous diagram, including its zero rows.
A positive previous rank ensures that the extra height-one columns were already present. -/
theorem rowLen_liftDiagram_succ {k step j i : ℕ} (hr : 0 < k + j * step)
    (hi : i < k + (j + 1) * step) (aτ κ g : ℕ) :
    (liftDiagram k step (j + 1) aτ κ g).rowLen i =
      (liftDiagram k step j aτ κ g).rowLen i + (2 * g - step) := by
  rw [rowLen_liftDiagram k step (j + 1) aτ κ g ⟨i, hi⟩]
  simp only [sum_range_succ, ite_eq_left hi, ← Nat.add_assoc]
  by_cases h : i < k + j * step
  · rw [rowLen_liftDiagram k step j aτ κ g ⟨i, h⟩]
  rw [rowLen_liftDiagram_eq_zero (le_of_not_gt h)]
  have hz : ∑ u ∈ range j, (if i < k + (u + 1) * step then 2 * g - step else 0) = 0 := by
    refine sum_eq_zero fun u hu ↦ ite_eq_right ?_
    exact not_lt_of_ge ((Nat.add_le_add_left
      (Nat.mul_le_mul_right step (Nat.succ_le_of_lt (mem_range.mp hu))) k).trans (le_of_not_gt h))
  have hi₀ : i ≠ 0 := by omega
  have hik : ¬i < k := by omega
  simp [hz, hi₀, hik]

end TauCeti.ThetaLift
