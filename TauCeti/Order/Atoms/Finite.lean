/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Interval.Finset.Basic

/-!
# Orders with finite principal ideals are strongly coatomic

Mathlib shows that a locally finite order is strongly atomic and strongly coatomic. For the second
half it is enough that the principal ideals `Set.Iic b` are finite, since then every interval
`Set.Icc a b` is finite. Dually, an order whose principal filters are finite is strongly atomic.
-/

public section

variable {α : Type*} [Preorder α]

/-- In an order whose principal ideals are finite, every `a < b` has some `x` with `a ≤ x ⋖ b`. -/
instance LocallyFiniteOrderBot.isStronglyCoatomic [LocallyFiniteOrderBot α] :
    IsStronglyCoatomic α :=
  let _ : LocallyFiniteOrder α := .ofFiniteIcc fun _ b =>
    (Set.finite_Iic b).subset fun _ hx => hx.2
  inferInstance

/-- In an order whose principal filters are finite, every `a < b` has some `x` with
`a ⋖ x ≤ b`. -/
instance LocallyFiniteOrderTop.isStronglyAtomic [LocallyFiniteOrderTop α] :
    IsStronglyAtomic α :=
  let _ : LocallyFiniteOrder α := .ofFiniteIcc fun a _ =>
    (Set.finite_Ici a).subset fun _ hx => hx.1
  inferInstance
