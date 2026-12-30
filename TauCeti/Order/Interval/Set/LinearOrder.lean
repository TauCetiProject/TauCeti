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
# Intervals in a linear order

This file collects set-difference identities for intervals in a linear order, the subdivision of
an interval at a window, and images of `Iio` under the exchange of two adjacent indices, extending
`Mathlib.Order.Interval.Set.LinearOrder`.

* `Set.Ioc_sdiff_Ioc_of_le`: subtracting `Ioc c a` from `Ioc c b` when `c ≤ a` leaves `Ioc a b`.
* `Set.exists_cut_Icc_of_le`: an interval `Icc x y` is cut by two points into a part below `m`, a
  part in `Icc m m'` and a part above `m'`.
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

/-- **Cutting an interval at a window.** In a linear order, an interval `[x, y]` is cut by two
points `p ≤ r` into a part below `m`, a part in `[m, m']` and a part above `m'`, each of which may
be a single point. -/
theorem exists_cut_Icc_of_le {α : Type*} [LinearOrder α] {x y m m' : α} (hxy : x ≤ y)
    (hm : m ≤ m') :
    ∃ p ∈ Icc x y, ∃ r ∈ Icc x y, p ≤ r ∧ (x = p ∨ p ≤ m) ∧ (p = r ∨ m ≤ p ∧ r ≤ m') ∧
      (r = y ∨ m' ≤ r) := by
  rcases le_total m x with hx | hx
  · rcases le_total y m' with hy | hy
    · exact ⟨x, ⟨le_rfl, hxy⟩, y, ⟨hxy, le_rfl⟩, hxy, .inl rfl, .inr ⟨hx, hy⟩, .inl rfl⟩
    rcases le_total x m' with hx' | hx'
    · exact ⟨x, ⟨le_rfl, hxy⟩, m', ⟨hx', hy⟩, hx', .inl rfl, .inr ⟨hx, le_rfl⟩, .inr le_rfl⟩
    · exact ⟨x, ⟨le_rfl, hxy⟩, x, ⟨le_rfl, hxy⟩, le_rfl, .inl rfl, .inl rfl, .inr hx'⟩
  · rcases le_total y m with hy | hy
    · exact ⟨y, ⟨hxy, le_rfl⟩, y, ⟨hxy, le_rfl⟩, le_rfl, .inr hy, .inl rfl, .inl rfl⟩
    rcases le_total y m' with hy' | hy'
    · exact ⟨m, ⟨hx, hy⟩, y, ⟨hxy, le_rfl⟩, hy, .inr le_rfl, .inr ⟨le_rfl, hy'⟩, .inl rfl⟩
    · exact ⟨m, ⟨hx, hy⟩, m', ⟨hx.trans hm, hy'⟩, hm, .inr le_rfl, .inr ⟨le_rfl, le_rfl⟩,
        .inr le_rfl⟩

/-- Exchanging the values of a family `c` at two adjacent indices `j ⋖ k` does not change the image
of `Set.Iio i`, for every `i ≠ k`. -/
theorem image_comp_swap_Iio {ι α : Type*} [LinearOrder ι] {j k : ι} (c : ι → α)
    (hjk : j ⋖ k) {i : ι} (hik : i ≠ k) :
    (c ∘ Equiv.swap j k) '' Set.Iio i = c '' Set.Iio i := by
  rw [Set.image_comp, (Equiv.swap_bijOn_self ?_).image_eq]
  exact ⟨fun hji ↦ (hjk.ge_of_gt hji).lt_of_ne hik.symm, hjk.lt.trans⟩

end Set
