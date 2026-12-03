/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Cardinality of finite subgroups

`TauCeti.Subgroup.card_lt_card_of_ne_top` gives a strict cardinality bound for proper subgroups
of finite groups.
-/

public section

namespace TauCeti.Subgroup

/-- A proper subgroup `H` of a finite group `G` has strictly smaller cardinality. -/
theorem card_lt_card_of_ne_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H ≠ ⊤) : Nat.card H < Nat.card G := by
  have hlt : Nat.card H < Nat.card (⊤ : Subgroup G) :=
    Subgroup.card_lt_of_lt hH.lt_top
  rwa [Subgroup.card_top] at hlt

end TauCeti.Subgroup
