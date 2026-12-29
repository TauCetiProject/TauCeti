/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed

/-!
# Indexed suprema in conditionally complete partial orders

This file collects lemmas on indexed suprema in a conditionally complete partial order with
suprema (`ConditionallyCompletePartialOrderSup`):

* `Monotone.ciSup_ite_le_eq`: replacing the values of a monotone family above an index `j`, and at
  indices incomparable to `j`, by a value at most its value at `j` leaves that value as the
  supremum.
* `TauCeti.cbiSup_eq_of_forall_le_of_le`: an indexed supremum over a predicate `p` equals an upper
  bound `c` with `sSup ∅ ≤ c` as soon as some `i₀` satisfying `p i₀` has `c ≤ f i₀ hi`.
-/

public section

open Set

/-- Replacing the values of a monotone family `z` at every index `i` with `¬i ≤ j` by a value
`t ≤ z j` leaves `z j` as the supremum. -/
theorem Monotone.ciSup_ite_le_eq {ι α : Type*} [Preorder ι] [DecidableLE ι]
    [ConditionallyCompletePartialOrderSup α] {z : ι → α} (hz : Monotone z) {j : ι} {t : α}
    (ht : t ≤ z j) : ⨆ i, (if i ≤ j then z i else t) = z j := by
  refine IsGreatest.csSup_eq ⟨⟨j, by simp⟩, forall_mem_range.2 fun i ↦ ?_⟩
  split_ifs with hi
  exacts [hz hi, ht]

namespace TauCeti

/-- If `sSup ∅ ≤ c`, every `f i h` (with `p i`) is at most `c`, and some `i₀` satisfies `p i₀`
with `c ≤ f i₀ hi`, then `⨆ (i) (h : p i), f i h = c`. -/
theorem cbiSup_eq_of_forall_le_of_le {ι : Sort*} {α : Type*}
    [ConditionallyCompletePartialOrderSup α] {p : ι → Prop} {f : ∀ i, p i → α} {c : α}
    (hc : sSup ∅ ≤ c) (hf : ∀ i (h : p i), f i h ≤ c) {i₀ : ι} (hi : p i₀)
    (hfi : c ≤ f i₀ hi) :
    ⨆ (i) (h : p i), f i h = c := by
  refine IsGreatest.csSup_eq
    ⟨⟨i₀, (ciSup_pos hi).trans (le_antisymm (hf i₀ hi) hfi)⟩, forall_mem_range.2 fun i ↦ ?_⟩
  by_cases h : p i
  · rw [ciSup_pos h]
    exact hf i h
  · rw [ciSup_neg h]
    exact hc

end TauCeti
