/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Group homomorphisms with finite image

A finite-index subgroup in the kernel forces the image to be finite.
Every element in that image then has finite order.
-/

public section

namespace MonoidHom

/-- A homomorphism whose kernel contains a finite-index subgroup has finite image. -/
theorem finite_range_of_le_ker {G G' : Type*} [Group G] [Group G'] {H : Subgroup G}
    [H.FiniteIndex] (ρ : G →* G') (h : H ≤ ρ.ker) : (Set.range ρ).Finite := by
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le h
  have : Finite ρ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  rw [← MonoidHom.coe_range]
  exact Set.toFinite _

/-- **Finite image gives finite order**: every element of a finite image of a group has finite
order. -/
theorem isOfFinOrder_of_finite_range {G H : Type*} [Group G] [Group H] (ρ : G →* H)
    (h : (Set.range ρ).Finite) (g : G) : IsOfFinOrder (ρ g) := by
  have : Finite ρ.range := h.to_subtype
  exact ρ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (ρ.rangeRestrict g))

end MonoidHom
