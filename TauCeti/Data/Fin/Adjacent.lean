/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Fin

/-!
# Adjacent positions of `Fin n`

The pairs of adjacent positions `t` and `t + 1` of `Fin n` are indexed by `i : Fin (n - 1)`, read
as the pair `i`, `i + 1` (`Fin.forall_adjacent_iff`). A tuple `Fin n → α` is monotone exactly when
it weakly increases between adjacent positions (`Fin.monotone_iff_forall_adjacent`); this is
Mathlib's `Fin.monotone_iff_le_succ` with the two positions given by their values, so that it also
covers `n = 0`.

## Main results

* `Fin.forall_adjacent_iff`: a statement about all adjacent pairs of positions of `Fin n` is a
  statement about all `i : Fin (n - 1)`.
* `Fin.forall_not_isMax_iff`: a statement about all `j : Fin (n + 1)` which are not maximal and
  their successors is a statement about all `j : Fin n`.
* `Fin.monotone_iff_forall_adjacent`: a tuple is monotone exactly when it weakly increases between
  adjacent positions.
* `Fin.exists_apply_castSucc_le_and_lt_apply_succ`: for a monotone tuple `s`, the intervals
  `[s i, s (i + 1))` between the values at adjacent positions `a ≤ i < b` cover `[s a, s b)`.
* `Fin.le_of_forall_le_of_monotone`: bounds over these intervals combine.
-/

public section

namespace Fin

variable {n : ℕ}

/-- A statement about all pairs of adjacent positions `t` and `t + 1` of `Fin n` is a statement
about all `i : Fin (n - 1)`, read as the pair `i`, `i + 1`. -/
theorem forall_adjacent_iff {p : Fin n → Fin n → Prop} :
    (∀ t t' : Fin n, (t' : ℕ) = t + 1 → p t t') ↔
      ∀ i : Fin (n - 1), p ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  refine ⟨fun h i => h _ _ rfl, fun h t t' ht => ?_⟩
  obtain ⟨m, hm⟩ := t'
  obtain rfl : m = t + 1 := ht
  exact h ⟨t, by omega⟩

/-- A statement about the positions `j` of `Fin (n + 1)` which are not maximal and their successors
`Order.succ j` is a statement about all `j : Fin n`, read as the pair `j.castSucc`, `j.succ`. -/
theorem forall_not_isMax_iff {p : Fin (n + 1) → Fin (n + 1) → Prop} :
    (∀ ⦃j⦄, ¬IsMax j → p j (Order.succ j)) ↔ ∀ j : Fin n, p j.castSucc j.succ := by
  refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa only [orderSucc_castSucc] using h (not_isMax_of_lt j.castSucc_lt_last)
  · obtain ⟨j, rfl⟩ := eq_castSucc_of_ne_last (x := j) (by rintro rfl; exact hj isMax_top)
    simpa only [orderSucc_castSucc] using h j

/-- A tuple `u : Fin n → α` is monotone exactly when it weakly increases between adjacent
positions. -/
theorem monotone_iff_forall_adjacent {α : Type*} [Preorder α] {u : Fin n → α} :
    Monotone u ↔ ∀ t t' : Fin n, (t' : ℕ) = t + 1 → u t ≤ u t' := by
  cases n with
  | zero => exact ⟨fun _ t => t.elim0, fun _ t => t.elim0⟩
  | succ n =>
    rw [Fin.monotone_iff_le_succ, forall_adjacent_iff]
    -- `Fin (n + 1 - 1)` is `Fin n`, and `i.castSucc`, `i.succ` are by definition the positions
    -- with values `i` and `i + 1`.
    exact forall_congr' fun i => Iff.rfl

/-- For a monotone tuple `s : Fin (n + 1) → α`, the intervals `[s i, s (i + 1))` between the values
at adjacent positions `a ≤ i < b` cover the interval `[s a, s b)`: every `y` with
`s a ≤ y < s b` lies in one of them. -/
theorem exists_apply_castSucc_le_and_lt_apply_succ {α : Type*} [LinearOrder α]
    {s : Fin (n + 1) → α} (hs : Monotone s) {a b : Fin (n + 1)} {y : α} (ha : s a ≤ y)
    (hb : y < s b) :
    ∃ i : Fin n, a ≤ i.castSucc ∧ i.castSucc < b ∧ s i.castSucc ≤ y ∧ y < s i.succ := by
  induction b using Fin.induction with
  | zero => exact absurd (hs (Fin.zero_le a)) (not_le.mpr (ha.trans_lt hb))
  | succ i ih =>
    by_cases hy : y < s i.castSucc
    · obtain ⟨j, h₁, h₂, h₃, h₄⟩ := ih hy
      exact ⟨j, h₁, h₂.trans i.castSucc_lt_succ, h₃, h₄⟩
    · refine ⟨i, not_lt.mp fun h ↦ ?_, i.castSucc_lt_succ, not_lt.mp hy, hb⟩
      exact (hb.trans_le ((hs (Fin.castSucc_lt_iff_succ_le.mp h)).trans ha)).false

/-- Bounds over the intervals `[s i, s (i + 1))` of a monotone `s : Fin (n + 1) → Fin (m + 1)`
combine: if `V i ≤ U l` for `s i ≤ l < s (i + 1)` and `w ≤ V i` for `a ≤ i < b`, then `w ≤ U l`
for `s a ≤ l < s b`. -/
theorem le_of_forall_le_of_monotone {β : Type*} [Preorder β] {m : ℕ}
    {s : Fin (n + 1) → Fin (m + 1)} (hs : Monotone s) {U : Fin m → β} {V : Fin n → β}
    (hV : ∀ i l, s i.castSucc ≤ l.castSucc → l.castSucc < s i.succ → V i ≤ U l)
    {a b : Fin (n + 1)} {w : β} (hw : ∀ i : Fin n, a ≤ i.castSucc → i.castSucc < b → w ≤ V i)
    (l : Fin m) (h₁ : s a ≤ l.castSucc) (h₂ : l.castSucc < s b) : w ≤ U l := by
  obtain ⟨i, hi₁, hi₂, hi₃, hi₄⟩ := exists_apply_castSucc_le_and_lt_apply_succ hs h₁ h₂
  exact (hw i hi₁ hi₂).trans (hV i l hi₃ hi₄)

end Fin
