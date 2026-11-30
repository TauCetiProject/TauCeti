/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Box counts in theta-lift diagrams

The jet degree is the number of boxes, not the number of columns. Count the boxes block by
block and track the exact decrease when the height-one columns at a marked place are erased.
The block conventions are those of `New.Data.liftDiagram` in `New/UpperBound/Objects/Weights.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Finset

namespace TauCeti.ThetaLift

/-- The diagram of a lift has height at most the source rank, so all its columns are strictly
below the target rank when the rank increases. -/
theorem colLen_zero_liftDiagram_le (k step j aτ κ g : ℕ) :
    (liftDiagram k step j aτ κ g).colLen 0 ≤ k + j * step := by
  by_contra! h
  have hmem := YoungDiagram.mem_iff_lt_colLen.mpr h
  simpa using YoungDiagram.mem_iff_lt_rowLen.mp hmem

/-- The number of boxes is the sum of height times multiplicity over the prescribed blocks.
If the source has rank zero, the extra first-row block is absent. -/
theorem card_liftDiagram (k step j aτ κ g : ℕ) :
    (liftDiagram k step j aτ κ g).card =
      (if 0 < k + j * step then aτ else 0) + k * (κ + 3 * g - (k + step) / 2) +
        ∑ u ∈ range j, (k + (u + 1) * step) * (2 * g - step) := by
  let n := k + j * step
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (colLen_zero_liftDiagram_le k step j aτ κ g)]
  calc
    _ = ∑ i ∈ range n, ((if i = 0 then aτ else 0) +
        (if i < k then κ + 3 * g - (k + step) / 2 else 0) +
          ∑ u ∈ range j, if i < k + (u + 1) * step then 2 * g - step else 0) := by
      exact sum_congr rfl fun i hi ↦
        rowLen_liftDiagram k step j aτ κ g (⟨i, mem_range.mp hi⟩ : Fin n)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_comm (s := range n) (t := range j)]
      rw [sum_ite_eq', Finset.sum_range_ite_lt _ (Nat.le_add_right k (j * step))]
      simp only [mem_range, sum_const, card_range, smul_eq_mul]
      congr 1
      exact sum_congr rfl fun u hu ↦ by
        have h := Nat.add_le_add_left
          (Nat.mul_le_mul_right step (Nat.succ_le_of_lt (mem_range.mp hu))) k
        rw [Finset.sum_range_ite_lt _ h]
        simp

/-- When the initial rank is at least two, zeroing the extra first-row block erases exactly
all height-one columns: the first row shrinks to the second row's length and all later rows
are unchanged. -/
theorem rowLen_liftDiagram_erase_heightOne {k step j : ℕ} (hk : 1 < k) (aτ κ g i : ℕ) :
    (liftDiagram k step j 0 κ g).rowLen i =
      (liftDiagram k step j aτ κ g).rowLen (max 1 i) := by
  by_cases hi : i = 0
  · subst i
    rw [max_eq_left (Nat.zero_le 1)]
    have hzero := rowLen_liftDiagram k step j 0 κ g ⟨0, by omega⟩
    have hone := rowLen_liftDiagram k step j aτ κ g ⟨1, by omega⟩
    have htail (u : ℕ) : 1 < k + (u + 1) * step := by omega
    have htail₀ (u : ℕ) : 0 < k + (u + 1) * step := Nat.zero_lt_of_lt (htail u)
    simp only [ite_self, Nat.one_ne_zero, ite_false, ite_eq_left (Nat.zero_lt_of_lt hk),
      ite_eq_left hk, ite_eq_left (htail _), ite_eq_left (htail₀ _), zero_add] at hzero hone
    exact hzero.trans hone.symm
  · rw [max_eq_right (by omega : 1 ≤ i)]
    by_cases hn : i < k + j * step
    · have hzero := rowLen_liftDiagram k step j 0 κ g ⟨i, hn⟩
      have hfull := rowLen_liftDiagram k step j aτ κ g ⟨i, hn⟩
      simp only [hi, ite_false, zero_add] at hzero hfull
      exact hzero.trans hfull.symm
    · simp [rowLen_liftDiagram_eq_zero (Nat.le_of_not_gt hn)]

/-- The extra first-row block contributes `aτ` boxes, or zero when there are no rows. -/
theorem card_liftDiagram_eq_add_card_liftDiagram_zero {k step j aτ κ g : ℕ} :
    (liftDiagram k step j aτ κ g).card =
      (if 0 < k + j * step then aτ else 0) + (liftDiagram k step j 0 κ g).card := by
  simp only [card_liftDiagram, ite_self, zero_add, add_assoc]

end TauCeti.ThetaLift
