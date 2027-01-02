/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# A pigeonhole for disjoint sets

A multiset of `n` points misses one of any `n + 1` pairwise disjoint sets, since each of its points
lies in at most one of them (`Multiset.exists_mem_forall_notMem_of_card_lt`). Applied to
consecutive intervals this finds a gap in a finite family of real numbers.
-/

public section

namespace Multiset

/-- **Pigeonhole for disjoint sets.** Among more than `card s` pairwise disjoint sets, one contains
no point of the multiset `s`. -/
theorem exists_mem_forall_notMem_of_card_lt {α ι : Type*} {s : Multiset α} {T : Finset ι}
    (hT : card s < T.card) {I : ι → Set α} (hI : (T : Set ι).PairwiseDisjoint I) :
    ∃ i ∈ T, ∀ a ∈ s, a ∉ I i := by
  classical
  by_contra! h
  refine (hT.trans_le ?_).not_ge (toFinset_card_le s)
  exact Finset.card_le_card_of_forall_subsingleton (fun i a ↦ a ∈ I i) (by simpa using h)
    fun a _ _ hi _ hj ↦ hI.elim_set hi.1 hj.1 a hi.2 hj.2

end Multiset
