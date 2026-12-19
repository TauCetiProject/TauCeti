/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Simple
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.GroupTheory.GroupAction.TwoTransitive.DoubleCoset

/-!
# The Suzuki groups are doubly transitive

Let `q = 2^(2m+1)` with `m ≠ 0`, let `Sz(q)` be `TauCeti.suzukiGroup m` and `B` its Borel
subgroup `TauCeti.Suzuki.borelSubgroupOf m`. The Bruhat decomposition `Sz(q) = B ∪ B w B`
(`TauCeti.Suzuki.mem_borelSubgroupOf_or_mem_doubleCoset`) says that the elements outside `B` form
a single double coset of `B`, so by the double coset criterion
(`Subgroup.isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset`) `Sz(q)` is doubly
transitive on the cosets of `B`. The normal core of `B` is trivial
(`TauCeti.Suzuki.normalCore_borelSubgroupOf`), so the action is faithful.

## Main results

* `TauCeti.Suzuki.isMultiplyPretransitive_two_suzukiGroup`: `Sz(q)` is doubly transitive on the
  cosets of its Borel subgroup.
* `TauCeti.Suzuki.faithfulSMul_suzukiGroup`: this action is faithful.

## References

* P. J. Cameron, *Notes on classical groups*, §7.2, Theorem 7.4 and the remarks after it.
-/

public section

namespace TauCeti.Suzuki

variable {m : ℕ}

/-- The Suzuki group `Sz(2^(2m+1))`, `m ≠ 0`, is doubly transitive on the cosets of its Borel
subgroup. -/
theorem isMultiplyPretransitive_two_suzukiGroup (hm : m ≠ 0) :
    MulAction.IsMultiplyPretransitive (suzukiGroup m) (suzukiGroup m ⧸ borelSubgroupOf m) 2 :=
  Subgroup.isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset le_rfl
    (mem_borelSubgroupOf_or_mem_doubleCoset m hm)

/-- The Suzuki group acts faithfully on the cosets of its Borel subgroup. -/
instance faithfulSMul_suzukiGroup :
    FaithfulSMul (suzukiGroup m) (suzukiGroup m ⧸ borelSubgroupOf m) :=
  (Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot _).mpr (normalCore_borelSubgroupOf m)

end TauCeti.Suzuki
