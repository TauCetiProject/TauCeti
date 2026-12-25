/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Order.Partition.Finpartition

/-!
# The partition of a finite type into the cycles of a permutation

A permutation `σ` of a finite type `α` partitions `α` into its cycles, a fixed point being a cycle
of length one: this is `Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)`. This file compares
that partition with a given finite partition `P` of `α`. The condition that the cycles of `σ` are
the parts of `P` is written pointwise, `∀ x y, σ.SameCycle x y ↔ y ∈ P.part x`, which is the form
in which it is usually verified.

## Main results

* `Finpartition.ofSetoid_sameCycle_eq_iff`: the partition of `α` into the cycles of `σ` is `P`
  exactly when, for every `x`, the points on the cycle of `x` are those of the part of `P`
  through `x`.
* `Finpartition.fullCycleType_eq_map_card_parts`: if the cycles of `σ` are the parts of `P`, then
  the cycle lengths of `σ` are the sizes of the parts of `P`.

## References

* C. Defant, AxiomMath/EnumerativeCombinatorics (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean`, from which
  `Finpartition.ofSetoid_sameCycle_eq_iff` is adapted.
-/

public section

open Equiv Equiv.Perm Finset

namespace Finpartition

variable {α : Type*} [Fintype α] [DecidableEq α] (P : Finpartition (univ : Finset α)) {σ : Perm α}

/-- The partition of a finite type into the cycles of a permutation `σ`, fixed points included, is
`P` exactly when, for every point `x`, the points on the cycle of `x` are those of the part of `P`
through `x`. -/
theorem ofSetoid_sameCycle_eq_iff [DecidableRel (SameCycle.setoid σ)] :
    ofSetoid (SameCycle.setoid σ) = P ↔ ∀ x y, σ.SameCycle x y ↔ y ∈ P.part x := by
  have hmem (x y : α) : y ∈ (ofSetoid (SameCycle.setoid σ)).part x ↔ σ.SameCycle x y :=
    mem_part_ofSetoid_iff_rel
  exact ⟨fun h x y => by rw [← h, hmem],
    fun h => ext_of_part fun x _ => Finset.ext fun y => (hmem x y).trans (h x y)⟩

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
