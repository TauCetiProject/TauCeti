/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.EventuallyConst

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite products over large finite sets of indices

This file complements `Mathlib.Order.Filter.AtTopBot.BigOperators`. In a cancellative commutative
monoid, the products of a family over finite sets of indices have a common value over all
sufficiently large finite sets exactly when the family has finite multiplicative support
(`TauCeti.eventuallyConst_finsetProd_iff`), and likewise for sums
(`TauCeti.eventuallyConst_finsetSum_iff`).
-/

public section

open Filter

namespace TauCeti

/-- The products of a family over finite sets of indices have a common value over all sufficiently
large finite sets exactly when the family has finite multiplicative support. -/
@[to_additive /-- The sums of a family over finite sets of indices have a common value over all
sufficiently large finite sets exactly when the family has finite support. -/]
theorem eventuallyConst_finsetProd_iff {ι M : Type*} [CancelCommMonoid M] (f : ι → M) :
    EventuallyConst (fun s : Finset ι ↦ ∏ i ∈ s, f i) atTop ↔ (Function.mulSupport f).Finite := by
  classical
  rw [eventuallyConst_atTop]
  constructor
  · rintro ⟨s, hs⟩
    refine s.finite_toSet.subset fun i hi ↦ ?_
    by_contra his
    have h := hs _ (Finset.subset_insert i s)
    rw [Finset.prod_insert his, mul_eq_right] at h
    exact hi h
  · intro hf
    exact ⟨hf.toFinset, fun s hs ↦
      (Finset.prod_subset hs fun i _ hi ↦ by simpa using hi).symm⟩

end TauCeti
