/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract

/-!
# Lifting bases through contraction

`Matroid.IsBasis'.contract_isBase_iff` extends `Matroid.Indep.contract_isBase_iff` to contraction
of an arbitrary set. This allows bases to be assembled successively along a flag.
-/

public section

open Set

namespace Matroid

variable {α : Type*} {M : Matroid α} {I C B : Set α}

/-- A base of the contraction by `C` is a set disjoint from `C` that completes a fixed
maximal independent subset of `C` to a base of `M`, even when `C` extends outside `M.E`. -/
theorem IsBasis'.contract_isBase_iff (hI : M.IsBasis' I C) :
    (M ／ C).IsBase B ↔ M.IsBase (B ∪ I) ∧ Disjoint B C := by
  have hcl : M.closure (B ∪ C) \ C = M.E \ C ↔ M.closure (B ∪ C) = M.E := by
    refine ⟨fun h ↦ (M.closure_subset_ground _).antisymm ?_, fun h ↦ by rw [h]⟩
    rw [← sdiff_union_inter M.E C, ← h, inter_comm]
    exact union_subset sdiff_subset
      ((M.inter_ground_subset_closure C).trans (M.closure_subset_closure subset_union_right))
  rw [isBase_iff_indep_closure_eq, hI.contract_indep_iff, disjoint_comm, contract_closure_eq,
    contract_ground, hcl, isBase_iff_indep_closure_eq,
    closure_union_congr_right hI.closure_eq_closure, and_right_comm]

/-- Given a basis `I` of `C`, a base of the contraction by `C` is exactly a set disjoint from
`C` that completes `I` to a base of the original matroid. -/
theorem IsBasis.contract_isBase_iff (hI : M.IsBasis I C) :
    (M ／ C).IsBase B ↔ M.IsBase (B ∪ I) ∧ Disjoint B C :=
  hI.isBasis'.contract_isBase_iff

end Matroid
