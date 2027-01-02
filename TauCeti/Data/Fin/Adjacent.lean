/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Fin
import TauCeti.Data.Fin.Basic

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
* `Fin.covBy_iff_exists_castSucc_succ`: the covering pairs of `Fin (n + 1)` are the pairs
  `(k.castSucc, k.succ)`.
* `Fin.monotone_iff_forall_adjacent`: a tuple is monotone exactly when it weakly increases between
  adjacent positions.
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

/-- The covering pairs of `Fin (n + 1)` are the pairs `(k.castSucc, k.succ)` for `k : Fin n`. -/
theorem covBy_iff_exists_castSucc_succ {a b : Fin (n + 1)} :
    a ⋖ b ↔ ∃ k : Fin n, k.castSucc = a ∧ k.succ = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := val_add_one_eq_of_covBy h
    exact ⟨⟨a, by omega⟩, rfl, Fin.ext this⟩
  · rintro ⟨k, rfl, rfl⟩
    exact k.castSucc_covBy_succ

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
