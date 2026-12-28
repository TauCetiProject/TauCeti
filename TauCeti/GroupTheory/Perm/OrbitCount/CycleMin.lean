/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.ComputedCycleType
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Counting the cycles of a permutation by their least or greatest points

Every cycle of a permutation of a finite linear order, fixed points included, contains exactly one
cycle minimum (`Equiv.Perm.IsCycleMin`) and exactly one cycle maximum (`Equiv.Perm.IsCycleMax`).
So each kind of point is counted by the number of cycles `TauCeti.orbitCount`.

## Main results

* `Equiv.Perm.card_filter_isCycleMin`, `Equiv.Perm.card_filter_isCycleMax`: the number of cycle
  minima, and the number of cycle maxima, is the number of cycles.

## References

* The statement of `Equiv.Perm.card_filter_isCycleMax` follows the private lemma
  `numCycles_eq_card_filter_cycleMax` in
  `EnumerativeCombinatorics/Permutation/CycleIndicator.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant, Apache-2.0.
-/

public section

open scoped Finset

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The number of cycle minima of a permutation is its number of cycles, fixed points included. -/
@[to_dual (attr := simp)
/-- The number of cycle maxima of a permutation is its number of cycles, fixed points included. -/]
theorem card_filter_isCycleMin (σ : Perm α) : #{i | σ.IsCycleMin i} = TauCeti.orbitCount σ := by
  rw [← image_cycleMin]
  apply card_eq_orbitCount_of_map_eq_fullCycleType
  -- the two sides differ only in the instances deciding equality in `α`
  convert (σ.fullCycleType_eq_map_card_filter σ.cycleMin
    fun _ _ => cycleMin_eq_cycleMin_iff.symm).symm

end Equiv.Perm
