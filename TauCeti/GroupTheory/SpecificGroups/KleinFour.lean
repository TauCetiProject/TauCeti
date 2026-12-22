/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Klein four-groups: transport along isomorphisms

Being a Klein four-group, that is having order four and exponent two, is invariant under group
isomorphism.

## Main results

* `MulEquiv.isKleinFour_congr`: of two isomorphic groups, one is a Klein four-group if and only
  if the other is.
-/

public section

namespace TauCeti

variable {G H : Type*} [Group G] [Group H]

/-- Of two isomorphic groups, one is a Klein four-group if and only if the other is. -/
@[to_additive _root_.AddEquiv.isAddKleinFour_congr
  /-- Of two isomorphic additive groups, one is a Klein four-group if and only if the other
  is. -/]
theorem _root_.MulEquiv.isKleinFour_congr (e : G ≃* H) : IsKleinFour G ↔ IsKleinFour H := by
  have hcard := Nat.card_congr e.toEquiv
  have hexp := Monoid.exponent_eq_of_mulEquiv e
  exact ⟨fun ⟨h4, h2⟩ ↦ ⟨hcard ▸ h4, hexp ▸ h2⟩,
    fun ⟨h4, h2⟩ ↦ ⟨hcard ▸ h4, hexp ▸ h2⟩⟩

end TauCeti
