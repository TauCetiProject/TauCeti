/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Actions by automorphisms on quotient groups

If a monoid `M` acts on a group `B` by endomorphisms and preserves a normal subgroup `N`, its action
on the cosets `B ⧸ N` is by endomorphisms of the quotient group.

## Main results

* `QuotientGroup.mulDistribMulAction`: the action of `M` on `B ⧸ N` by endomorphisms.
-/

public section

namespace QuotientGroup

variable {M B : Type*} [Monoid M] [Group B] [MulDistribMulAction M B]

/-- An action of a monoid on a group `B` by endomorphisms that preserves a normal subgroup `N`
descends to an action by endomorphisms on the quotient group `B ⧸ N`. The action on cosets is
Mathlib's `MulAction.quotient`; its hypothesis is supplied by `MulAction.quotientAction_of_smul_mem`
from `m • b ∈ N` for `b ∈ N`. -/
instance mulDistribMulAction (N : Subgroup B) [N.Normal] [MulAction.QuotientAction M N] :
    MulDistribMulAction M (B ⧸ N) where
  smul_mul m := by
    rintro ⟨x⟩ ⟨y⟩
    exact congrArg (QuotientGroup.mk (s := N)) (smul_mul' m x y)
  smul_one m := congrArg (QuotientGroup.mk (s := N)) (smul_one m)

end QuotientGroup
