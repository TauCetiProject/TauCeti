/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
import TauCeti.Data.Finset.Sort

/-!
# The rank of an element in a finset

For a finset `s` of a linear order, the number `#{z ∈ s | z < x}` of elements of `s` below `x` is
the rank of `x` in `s`. For `x ∈ s` it is less than `#s` (`Finset.card_filter_lt_lt_card`), and
the ranks of `x` and of any `y` compare as `x` and `y` do
(`Finset.card_filter_lt_lt_card_filter_lt_iff`). The ranks of the elements of `s` are
`0, 1, …, #s - 1` (`Finset.image_card_filter_lt_eq_range`): the element of rank `m` is the `m`-th
element of `s` in increasing order (`Finset.card_filter_lt_orderEmbOfFin`).

## Main results

* `Finset.card_filter_lt_lt_card_filter_lt_iff`: for `x ∈ s`,
  `#{z ∈ s | z < x} < #{z ∈ s | z < y} ↔ x < y`.
* `Finset.image_card_filter_lt_eq_range`: the ranks of the elements of `s` are the numbers below
  `#s`.
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder α] {s : Finset α} {x y : α}

/-- An element of `s` has fewer than `#s` elements of `s` below it. -/
theorem card_filter_lt_lt_card (hx : x ∈ s) : #{z ∈ s | z < x} < #s :=
  card_lt_card (filter_ssubset.mpr ⟨x, hx, lt_irrefl x⟩)

/-- **The rank in a finset is strictly monotone**: for `x ∈ s`, the numbers of elements of `s`
below `x` and below `y` compare as `x` and `y` do. -/
theorem card_filter_lt_lt_card_filter_lt_iff (hx : x ∈ s) :
    #{z ∈ s | z < x} < #{z ∈ s | z < y} ↔ x < y := by
  refine ⟨fun h ↦ not_le.mp fun hyx ↦ h.not_ge (card_le_card fun z hz ↦ ?_),
    fun hxy ↦ card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).mpr
      ⟨x, mem_filter.mpr ⟨hx, hxy⟩, fun h ↦ (mem_filter.mp h).2.false⟩)⟩
  · rw [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le hyx⟩
  · rw [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩

variable (s) in
/-- **The ranks in `s` are `0, 1, …, #s - 1`**: the element of rank `m` is the `m`-th element of
`s` in increasing order (`Finset.card_filter_lt_orderEmbOfFin`). -/
theorem image_card_filter_lt_eq_range : s.image (fun x ↦ #{z ∈ s | z < x}) = range #s := by
  refine Subset.antisymm (fun m hm ↦ ?_) fun m hm ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (card_filter_lt_lt_card hx)
  · exact mem_image.mpr ⟨s.orderEmbOfFin rfl ⟨m, mem_range.mp hm⟩, orderEmbOfFin_mem s rfl _,
      card_filter_lt_orderEmbOfFin s rfl _⟩

end Finset
