/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CountableSupClosed

import Mathlib.Order.PartialSups

/-!
# Countable closures of sup-closed and inf-closed families

If a family of elements of a complete lattice is closed under binary joins, then the elements of
its countable join closure are the suprema of monotone sequences of the family, and dually for
meets and antitone sequences.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/CompactSystem.lean` by Rémy Degenne, declarations
`SupClosed.mem_countableSupClosure_iff_monotone` and
`InfClosed.mem_countableInfClosure_iff_antitone`.
-/

public section

variable {α : Type*} [CompleteLattice α] {S : Set α} {a : α}

/-- If `S` is closed under binary suprema, the elements of its countable supremum closure are the
suprema of monotone sequences of elements of `S`. -/
theorem SupClosed.mem_countableSupClosure_iff_monotone (hS : SupClosed S) :
    a ∈ countableSupClosure S ↔ ∃ t : ℕ → α, (∀ n, t n ∈ S) ∧ Monotone t ∧ ⨆ n, t n = a := by
  rw [mem_countableSupClosure_iff_iSup]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨partialSups t, fun n ↦ ?_, (partialSups t).monotone, ?_⟩,
    fun ⟨t, ht, _, h⟩ ↦ ⟨t, ht, h⟩⟩
  · rw [partialSups_apply]
    exact hS.finsetSup'_mem _ fun i _ ↦ ht i
  · rw [iSup_partialSups_eq, h]

/-- If `S` is closed under binary infima, the elements of its countable infimum closure are the
infima of antitone sequences of elements of `S`. -/
theorem InfClosed.mem_countableInfClosure_iff_antitone (hS : InfClosed S) :
    a ∈ countableInfClosure S ↔ ∃ t : ℕ → α, (∀ n, t n ∈ S) ∧ Antitone t ∧ ⨅ n, t n = a := by
  rw [mem_countableInfClosure_iff_iInf]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ?_, fun ⟨t, ht, _, h⟩ ↦ ⟨t, ht, h⟩⟩
  obtain ⟨u, hu, hu_mono, hua⟩ := hS.dual.mem_countableSupClosure_iff_monotone.mp
    (mem_countableSupClosure_iff_iSup.mpr
      ⟨fun n ↦ OrderDual.toDual (t n), ht, by rw [← toDual_iInf, h]⟩)
  exact ⟨fun n ↦ OrderDual.ofDual (u n), hu, fun _ _ hmn ↦ hu_mono hmn,
    by rw [← ofDual_iSup, hua, OrderDual.ofDual_toDual]⟩
