/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SuccPred.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Fin

/-!
# Adjacent positions of `Fin n`

The pairs of adjacent positions `t` and `t + 1` of `Fin n` are indexed by `i : Fin (n - 1)`, read
as the pair `i`, `i + 1` (`Fin.forall_adjacent_iff`). A tuple `Fin n → α` is monotone exactly when
it weakly increases between adjacent positions (`Fin.monotone_iff_forall_adjacent`); this is
Mathlib's `Fin.monotone_iff_le_succ` with the two positions given by their values, so that it also
covers `n = 0`.

If an antitone tuple `a : Fin (n + 1) → M` drops by more than `n • c` in total, then it drops by
more than `c` between two adjacent positions. So the step function with the value `c` before this
drop and `0` after it can be subtracted from `a` without destroying antitonicity
(`Antitone.exists_antitone_sub_indicator_Iio`).

## Main results

* `Fin.forall_adjacent_iff`: a statement about all adjacent pairs of positions of `Fin n` is a
  statement about all `i : Fin (n - 1)`.
* `Fin.forall_not_isMax_iff`: a statement about all `j : Fin (n + 1)` which are not maximal and
  their successors is a statement about all `j : Fin n`.
* `Fin.monotone_iff_forall_adjacent`: a tuple is monotone exactly when it weakly increases between
  adjacent positions.
* `Antitone.exists_antitone_sub_indicator_Iio`: a step function can be split off an antitone tuple
  with a large total drop.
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

end Fin

/-- If an antitone tuple `a` of length `n + 1` drops by more than `n • c` in total, then for some
position `i` the tuple stays antitone when `c` is subtracted from its entries before `i + 1`. -/
theorem Antitone.exists_antitone_sub_indicator_Iio {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {n : ℕ} {a : Fin (n + 1) → M} (ha : Antitone a) {c : M}
    (h : n • c < a 0 - a (Fin.last n)) :
    ∃ i : Fin n, Antitone (a - (Set.Iio i.succ).indicator fun _ ↦ c) := by
  -- The drops between adjacent positions add up to the total drop, so one of them exceeds `c`.
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), c < a i.castSucc - a i.succ :=
    Finset.exists_lt_of_sum_lt (by
      rwa [Fin.sum_univ_castSucc_sub_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin])
  refine ⟨i, Fin.antitone_iff_succ_le.2 fun j ↦ ?_⟩
  have hj := ha j.castSucc_le_succ
  simp only [Pi.sub_apply, Set.indicator_apply, Set.mem_Iio, Fin.succ_lt_succ_iff,
    Fin.castSucc_lt_succ_iff]
  obtain hji | rfl | hij := lt_trichotomy j i
  · simpa [hji, hji.le] using hj
  · simpa using (lt_sub_comm.1 hi).le
  · simpa [hij.not_gt, hij.not_ge] using hj
