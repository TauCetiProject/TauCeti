/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The inverse of the equivalence between a product subgroup and the product of its factors

`TauCeti.Algebra.Group.Subgroup.Prod` computes the components of `Subgroup.prodEquiv`. This file
computes its inverse: a pair goes to the pair of the underlying elements. The statement carries
`@[to_additive]` for additive subgroups.
-/

public section

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G']

/-- The inverse of `Subgroup.prodEquiv` sends a pair to the pair of the underlying elements. -/
@[to_additive (attr := simp) /-- The inverse of `AddSubgroup.prodEquiv` sends a pair to the pair of
the underlying elements. -/]
theorem coe_prodEquiv_symm_apply {H : Subgroup G} {K : Subgroup G'} (p : H × K) :
    (((H.prodEquiv K).symm p : H.prod K) : G × G') = (↑p.1, ↑p.2) :=
  (rfl)

end Subgroup
