/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Preorder.Finite

/-!
# Orders with finite principal ideals are strongly coatomic

Mathlib shows that a locally finite order is strongly atomic and strongly coatomic. For the second
half it is enough that the principal ideals `Set.Iic b` are finite: if `a < b`, a maximal element
of the finite set of all `x` with `a ≤ x < b` is covered by `b`. Dually, an order whose principal
filters are finite is strongly atomic.
-/

public section

variable {α : Type*} [Preorder α]

/-- In an order whose principal ideals are finite, every `a < b` has some `x` with `a ≤ x ⋖ b`. -/
@[to_dual /-- In an order whose principal filters are finite, every `a < b` has some `x` with
`a ⋖ x ≤ b`. -/]
instance LocallyFiniteOrderBot.isStronglyCoatomic [LocallyFiniteOrderBot α] :
    IsStronglyCoatomic α where
  exists_covBy_le_of_gt b a hab := by
    have hfin : {x | a ≤ x ∧ x < b}.Finite :=
      (LocallyFiniteOrderBot.finsetIio b).finite_toSet.subset fun x hx =>
        (LocallyFiniteOrderBot.finset_mem_Iio b x).2 hx.2
    obtain ⟨x, hx⟩ := hfin.exists_maximal ⟨a, le_rfl, hab⟩
    exact ⟨x, ⟨hx.prop.2, fun c hxc hcb =>
      hxc.not_ge (hx.le_of_ge ⟨hx.prop.1.trans hxc.le, hcb⟩ hxc.le)⟩, hx.prop.1⟩
