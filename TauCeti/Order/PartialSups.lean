/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PartialSups

/-!
# Partial suprema of a sequence restarted at a later time

For a sequence `S : ℕ → α` in a join-semilattice, the partial supremum of `S` up to time `t + k` is
the join of the one up to time `t` and of the one up to time `k` of the sequence restarted at `t`
(`TauCeti.partialSups_add`). If `S t` is at least all the earlier values, only the restarted
sequence matters (`TauCeti.partialSups_add_of_forall_lt_le`).
-/

public section

namespace TauCeti

variable {α : Type*} [SemilatticeSup α]

/-- The partial supremum up to time `t + k` is the join of the partial supremum up to time `t` and
of the partial supremum up to time `k` of the sequence restarted at time `t`. -/
theorem partialSups_add (S : ℕ → α) (t k : ℕ) :
    partialSups S (t + k) = partialSups S t ⊔ partialSups (fun i ↦ S (t + i)) k := by
  refine le_antisymm (partialSups_le _ _ _ fun j hj ↦ ?_)
    (sup_le ((partialSups S).monotone (Nat.le_add_right t k))
      (partialSups_le _ _ _ fun i hi ↦ le_partialSups_of_le S (Nat.add_le_add_left hi t)))
  rcases le_total j t with hjt | hjt
  · exact (le_partialSups_of_le S hjt).trans le_sup_left
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjt
    exact (le_partialSups_of_le (fun i ↦ S (t + i)) (Nat.le_of_add_le_add_left hj)).trans
      le_sup_right

/-- If `S t` is at least all the earlier values of `S`, the partial supremum up to time `t + k` is
the partial supremum up to time `k` of the sequence restarted at time `t`. -/
theorem partialSups_add_of_forall_lt_le {S : ℕ → α} {t : ℕ} (h : ∀ j < t, S j ≤ S t) (k : ℕ) :
    partialSups S (t + k) = partialSups (fun i ↦ S (t + i)) k := by
  rw [partialSups_add, sup_eq_right]
  refine partialSups_le _ _ _ fun j hj ↦ ?_
  refine le_trans ?_ (le_partialSups_of_le (fun i ↦ S (t + i)) k.zero_le)
  rcases hj.lt_or_eq with hlt | rfl
  exacts [h j hlt, le_rfl]

end TauCeti
