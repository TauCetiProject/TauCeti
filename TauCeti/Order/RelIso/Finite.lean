/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.RelIso.Basic
import Mathlib.Basic.Finite.Prod

/-!
# Finiteness of relation isomorphisms

Relation isomorphisms with finite codomain form a finite type. In particular, this supplies
finiteness of the automorphism group of a finite graph when counting automorphic translates
of a coclique.
-/

public section

namespace TauCeti

/-- There are finitely many relation isomorphisms with finite codomain. -/
instance instFiniteRelIsoOfFiniteRight {α β : Type*} [Finite β]
    {r : α → α → Prop} {s : β → β → Prop} : Finite (r ≃r s) :=
  Finite.of_injective _ RelIso.toEquiv_injective

end TauCeti
