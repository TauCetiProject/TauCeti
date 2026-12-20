/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract

/-!
# Lifting bases through contraction

`Matroid.IsBasis.contract_isBase_iff` extends `Matroid.Indep.contract_isBase_iff` to contraction
of an arbitrary set. This allows bases to be assembled successively along a flag.
-/

public section

open Set

namespace Matroid

/-- Given a basis `I` of `C`, a base of the contraction by `C` is exactly a set disjoint from
`C` that completes `I` to a base of the original matroid. -/
theorem IsBasis.contract_isBase_iff {α : Type*} {M : Matroid α} {I C B : Set α}
    (hI : M.IsBasis I C) :
    (M ／ C).IsBase B ↔ M.IsBase (B ∪ I) ∧ Disjoint B C := by
  have hd : (M ／ I).Coindep (C \ I) := by
    rw [coindep_def]
    apply (coloops_indep _).subset
    rw [dual_coloops]
    exact hI.sdiff_subset_loops_contract
  rw [hI.contract_eq_contract_delete, hd.delete_isBase_iff, hI.indep.contract_isBase_iff,
    and_assoc, ← disjoint_union_right, union_sdiff_cancel hI.subset]

end Matroid
