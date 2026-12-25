/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Cover
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Interval set identities in a linear order

This file collects identities for intervals in a linear order, extending
`Mathlib.Order.Interval.Set.LinearOrder`: set differences of intervals, and images of `Iio` under
the exchange of two adjacent indices.

* `Set.Ioc_sdiff_Ioc_of_le`: subtracting `Ioc c a` from `Ioc c b` when `c ≤ a` leaves `Ioc a b`.
* `Set.image_comp_swap_Iio`: exchanging the values of a family at two adjacent indices `j ⋖ k`
  does not change its image of `Iio i`, for `i ≠ k`.
-/

public section

namespace Set

/-- Subtracting a sub-interval `Ioc c a` from `Ioc c b` when `c ≤ a` leaves `Ioc a b`. -/
theorem Ioc_sdiff_Ioc_of_le {α : Type*} [LinearOrder α] {c a b : α} (hca : c ≤ a) :
    Ioc c b \ Ioc c a = Ioc a b := by
  rw [← Ioi_inter_Iic (a := c) (b := a), sdiff_inter,
    sdiff_eq_empty.mpr Ioc_subset_Ioi_self, empty_union, Ioc_sdiff_Iic,
    max_eq_right hca]

/-- Exchanging the values of a family `c` at two adjacent indices `j ⋖ k` does not change the image
of `Set.Iio i`, for every `i ≠ k`. -/
theorem image_comp_swap_Iio {ι α : Type*} [LinearOrder ι] {j k : ι} (c : ι → α)
    (hjk : j ⋖ k) {i : ι} (hik : i ≠ k) :
    (c ∘ Equiv.swap j k) '' Set.Iio i = c '' Set.Iio i := by
  rw [Set.image_comp, (Equiv.swap_bijOn_self ?_).image_eq]
  exact ⟨fun hji ↦ (hjk.ge_of_gt hji).lt_of_ne hik.symm, hjk.lt.trans⟩

end Set
