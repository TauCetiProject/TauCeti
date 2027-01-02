/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# A pigeonhole for disjoint sets

A finite set of `n` points misses one of any `n + 1` pairwise disjoint sets, since each of its
points lies in at most one of them (`Finset.exists_mem_forall_notMem_of_card_lt`). Applied to
consecutive intervals this finds a gap in a finite family of real numbers.
-/

public section

namespace Finset

/-- **Pigeonhole for disjoint sets.** Among more than `#S` pairwise disjoint sets, one contains no
point of the finite set `S`. -/
theorem exists_mem_forall_notMem_of_card_lt {α ι : Type*} {S : Finset α} {T : Finset ι}
    (hT : S.card < T.card) {I : ι → Set α} (hI : (T : Set ι).PairwiseDisjoint I) :
    ∃ i ∈ T, ∀ a ∈ S, a ∉ I i := by
  by_contra! h
  exact hT.not_ge <| card_le_card_of_forall_subsingleton (fun i a ↦ a ∈ I i) h
    fun a _ _ hi _ hj ↦ hI.elim_set hi.1 hj.1 a hi.2 hj.2

end Finset
