/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Rank under contraction of a nonloop

`Matroid.eRk_contract_eq_sub_one` computes extended rank after contracting a nonloop,
using Mathlib’s contraction formula for bases.
-/

public section

open Set
open scoped Matroid

namespace Matroid

/-- After contracting a nonloop `e`, the extended rank of `A` is the extended rank of
`A ∪ {e}` in the original matroid minus one. The set `A` need not lie in the contracted
ground set because `Matroid.eRk` ignores elements outside the ground set. -/
theorem eRk_contract_eq_sub_one {α : Type*} (M : Matroid α) (A : Set α) {e : α}
    (he : M.IsNonloop e) : (M ／ {e}).eRk A = M.eRk (A ∪ {e}) - 1 := by
  obtain ⟨I, hI, heI⟩ := he.indep.subset_isBasis'_of_subset (X := A ∪ {e}) subset_union_right
  have hContract : (M ／ {e}).IsBasis' (I \ {e}) (A ∪ {e}) :=
    hI.contract_isBasis'_sdiff_of_subset heI
  have heGround : e ∉ (M ／ {e}).E := by simp [contract_ground]
  have hRank : (M ／ {e}).eRk (A ∪ {e}) = (M ／ {e}).eRk A := by
    rw [union_singleton, eRk_insert_of_notMem_ground _ heGround]
  have hCard : (I \ {e}).encard = I.encard - 1 := by
    rw [encard_sdiff heI (finite_singleton e), encard_singleton]
  rw [← hRank, hContract.eRk_eq_encard, hCard, hI.eRk_eq_encard]

end Matroid
