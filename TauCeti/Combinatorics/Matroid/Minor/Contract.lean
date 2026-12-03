/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Extended rank under matroid contraction

`Matroid.eRk_contract_add_one` states that the extended rank of `A` after contracting
a nonloop `e`, plus one, equals the original extended rank of `A ∪ {e}`.
This is the rank identity behind the nonloop contraction term in the Tutte polynomial
deletion-contraction recurrence.
-/

public section

open Set
open scoped Matroid

namespace Matroid

/-- Contracting a nonloop `e` gives a matroid in which the extended rank of `A`, plus one,
equals the original extended rank of `A ∪ {e}`. The set `A` need not lie in the
contracted ground set. -/
theorem eRk_contract_add_one {α : Type*} (M : Matroid α) (A : Set α) {e : α}
    (he : M.IsNonloop e) : (M ／ {e}).eRk A + 1 = M.eRk (A ∪ {e}) := by
  obtain ⟨I, hI, heI⟩ := he.indep.subset_isBasis'_of_subset (X := A ∪ {e}) subset_union_right
  have hContract : (M ／ {e}).IsBasis' (I \ {e}) (A ∪ {e}) :=
    hI.contract_isBasis'_sdiff_of_subset heI
  have hRank : (M ／ {e}).eRk (A ∪ {e}) = (M ／ {e}).eRk A := by
    rw [union_singleton, eRk_insert_of_notMem_ground _ (by simp)]
  rw [← hRank, hContract.eRk_eq_encard, hI.eRk_eq_encard]
  exact encard_sdiff_singleton_add_one (singleton_subset_iff.mp heI)

end Matroid
