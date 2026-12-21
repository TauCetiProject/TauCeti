/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fintype.Order

/-!
# Maximizers of finite families

A nonempty finite subfamily of a bounded family has the same supremum as the original family exactly
when it contains a maximizer.

Replacing the values of a monotone finite family above an index `j`, and at indices incomparable
to `j`, by a value at most its value at `j` leaves that value as the supremum
(`Monotone.ciSup_ite_le_eq`).
-/

public section

namespace TauCeti

/-- For a family `x` bounded above and a nonempty finite index type `κ`, the maximum of `x ∘ k`
equals the supremum of `x` exactly when some `k j` maximizes `x`. -/
theorem ciSup_comp_eq_ciSup_iff {α ι κ : Type*} [ConditionallyCompleteLinearOrder α]
    [Nonempty κ] [Finite κ] {x : ι → α} (hx : BddAbove (Set.range x)) (k : κ → ι) :
    ⨆ j, x (k j) = ⨆ l, x l ↔ ∃ j, x (k j) = ⨆ l, x l := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ x (k j))
    exact ⟨j, hj.trans h⟩
  · rintro ⟨j, hj⟩
    exact le_antisymm (ciSup_le fun l ↦ le_ciSup hx (k l))
      (hj.symm.le.trans (le_ciSup (Finite.bddAbove_range fun l ↦ x (k l)) j))

end TauCeti

namespace Monotone

/-- Replacing the values of a monotone finite family `z` at every index `i` with `¬i ≤ j` by a value
`t ≤ z j` leaves `z j` as the supremum. -/
theorem ciSup_ite_le_eq {α ι : Type*} [ConditionallyCompleteLattice α] [Finite ι] [Preorder ι]
    [DecidableLE ι] {z : ι → α} (hz : Monotone z) {j : ι} {t : α} (ht : t ≤ z j) :
    ⨆ i, (if i ≤ j then z i else t) = z j := by
  have : Nonempty ι := ⟨j⟩
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le j ?_)
  · split_ifs with hi
    exacts [hz hi, ht]
  · simp

end Monotone
