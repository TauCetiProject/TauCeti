/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorting the image of a tuple under a strictly decreasing map

A strictly decreasing map, for instance `x ↦ -x` in an ordered additive group, exchanges the
increasing and the decreasing order of the entries of a tuple and keeps equal entries equal. Since
`Tuple.sort` and `Tuple.sortDesc` are both stable, it also exchanges the two sorting permutations,
and not only the sorted tuples.

## Main results

* `Tuple.sortDesc_comp_of_strictAnti`: sorting `g ∘ f` in decreasing order, for a strictly
  decreasing map `g`, is sorting `f` in increasing order.
* `Tuple.sort_comp_of_strictAnti`: sorting `g ∘ f` in increasing order is sorting `f` in decreasing
  order.
-/

public section

namespace Tuple

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {g : α → β} {n : ℕ}

/-- Sorting the image of a tuple under a strictly decreasing map, for instance `x ↦ -x`, in
decreasing order is sorting the tuple in increasing order, by the same permutation. -/
theorem sortDesc_comp_of_strictAnti (hg : StrictAnti g) (f : Fin n → α) :
    sortDesc (g ∘ f) = sort f :=
  (eq_sortDesc_iff.2 ⟨hg.antitone.comp_monotone (monotone_sort f),
    fun _ _ hij h ↦ isStable_sort f hij (hg.injective h)⟩).symm

/-- Sorting the image of a tuple under a strictly decreasing map, for instance `x ↦ -x`, in
increasing order is sorting the tuple in decreasing order, by the same permutation. -/
theorem sort_comp_of_strictAnti (hg : StrictAnti g) (f : Fin n → α) :
    sort (g ∘ f) = sortDesc f :=
  (eq_sort_iff.2 ⟨hg.antitone.comp (antitone_sortDesc f),
    fun _ _ hij h ↦ isStable_sortDesc f hij (hg.injective h)⟩).symm

end Tuple
