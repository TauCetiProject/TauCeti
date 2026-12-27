/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.GroupTheory.Perm.Partition

/-!
# The partition of a finite type into the cycles of a permutation

A permutation `σ` of a finite type `α` partitions `α` into its cycles, a fixed point being a cycle
of length one: this is `Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)`. This file compares
that partition with a given finite partition `P` of `α`. The condition that the cycles of `σ` are
the parts of `P` is written pointwise, `∀ x y, σ.SameCycle x y ↔ y ∈ P.part x`, which is the form
in which it is usually verified; by `Finpartition.ofSetoid_eq_iff` it says that the partition into
cycles is `P`.

## Main results

* `Finpartition.fullCycleType_eq_map_card_parts`: if the cycles of `σ` are the parts of `P`, then
  the cycle lengths of `σ` are the sizes of the parts of `P`.
-/

public section

open Equiv Equiv.Perm Finset

namespace Finpartition

variable {α : Type*} [Fintype α] [DecidableEq α] (P : Finpartition (univ : Finset α)) {σ : Perm α}

/-- If the cycles of a permutation `σ`, fixed points included, are the parts of `P`, then the cycle
lengths of `σ`, one for each fixed point included, are the sizes of the parts of `P`. -/
theorem fullCycleType_eq_map_card_parts (h : ∀ x y, σ.SameCycle x y ↔ y ∈ P.part x) :
    σ.fullCycleType = P.parts.val.map card := by
  rw [fullCycleType_eq_map_card_filter σ P.part fun x y => by
    rw [h, P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x), eq_comm]]
  refine Multiset.map_congr (congrArg Finset.val ?_) fun B hB => ?_
  · ext B
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ P.part_mem.2 (mem_univ x), fun hB => by
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
      exact ⟨x, P.part_eq_of_mem hB hx⟩⟩
  · congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact P.part_eq_iff_mem hB

end Finpartition
