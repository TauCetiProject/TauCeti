/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Klein four-groups: transport along isomorphisms, and the product of all elements

Being a Klein four-group, that is having order four and exponent two, is invariant under group
isomorphism. In a commutative Klein four-group `{1, x, y, xy}` the product of all four elements is
`x² y² = 1`.

## Main results

* `MulEquiv.isKleinFour_congr`: of two isomorphic groups, one is a Klein four-group if and only
  if the other is.
* `IsKleinFour.prod_univ_eq_one`: the product of all elements of a Klein four-group is `1`.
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

namespace IsKleinFour

variable {G : Type*} [CommGroup G] [Fintype G] [IsKleinFour G]

/-- **The product of all elements of a Klein four-group is `1`**: they are `1`, `x`, `y` and
`x * y` for any two distinct nonidentity elements `x` and `y`. -/
@[to_additive
  /-- **The sum of all elements of a Klein four-group is `0`**: they are `0`, `x`, `y` and `x + y`
  for any two distinct nonzero elements `x` and `y`. -/]
theorem prod_univ_eq_one : ∏ g : G, g = 1 := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (Finset.one_lt_card (s := Finset.univ.erase (1 : G))).1 (by simp)
  rw [← IsKleinFour.eq_finset_univ (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy) hxy]
  simp [Finset.prod_insert, Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase hy, hxy,
    mul_eq_one_iff_eq_inv, IsKleinFour.inv_eq_self, mul_mul_mul_comm x y, IsKleinFour.mul_self]

end IsKleinFour
