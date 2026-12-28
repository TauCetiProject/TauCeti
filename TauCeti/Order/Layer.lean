/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
import TauCeti.Order.KrullDimension

/-!
# The layers of a subset of an ordered set

A subset `s` of an ordered set is itself ordered, and its points are sorted by their height in `s`,
the greatest length of a chain of `s` ending there. The points of height `k`, at which the longest
chain ending there has `k + 1` elements, form the `k`-th *layer* `s.heightLayer k`. In a partial
order every layer is an antichain, and the layers of a finite set partition it. The layers are also
obtained by removing the minimal points again and again (`Set.mem_heightLayer_iff_minimal`).

## Main definitions

* `Set.heightLayer`: the points of a set of a given height in the set.

## Main results

* `Set.isAntichain_heightLayer`: the layers are antichains.
* `Set.pairwise_disjoint_heightLayer`, `Set.Finite.iUnion_heightLayer`: the layers are disjoint, and
  those of a finite set cover it.
* `Set.mem_heightLayer_iff_minimal`: a layer consists of the minimal points outside the earlier
  layers.
* `Set.heightLayer_image_orderEmbedding`: an order embedding carries layers to layers.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.13, p. 325, where the layers are defined by removing minimal elements.
-/

public section

namespace Set

variable {α β : Type*}

section Preorder

variable [Preorder α] [Preorder β] {s : Set α} {k : ℕ} {x : α}

/-- The `k`-th **layer** of a subset `s` of an ordered set: the points of `s` at which the longest
chain of `s` ending there has length `k`, that is `k + 1` elements. -/
def heightLayer (s : Set α) (k : ℕ) : Set α :=
  Subtype.val '' {x : s | Order.height x = k}

theorem mem_heightLayer_iff : x ∈ s.heightLayer k ↔ ∃ h : x ∈ s, Order.height (⟨x, h⟩ : s) = k := by
  simp [heightLayer]

/-- A point of `s` lies in the layer given by its height in `s`. -/
@[simp]
theorem coe_mem_heightLayer_iff {x : s} : (x : α) ∈ s.heightLayer k ↔ Order.height x = k := by
  simp [mem_heightLayer_iff]

theorem heightLayer_subset (s : Set α) (k : ℕ) : s.heightLayer k ⊆ s :=
  Subtype.coe_image_subset s _

@[simp]
theorem heightLayer_empty (k : ℕ) : (∅ : Set α).heightLayer k = ∅ :=
  subset_empty_iff.mp (heightLayer_subset ∅ k)

/-- Distinct layers are disjoint. -/
theorem pairwise_disjoint_heightLayer (s : Set α) :
    Pairwise fun j k => Disjoint (s.heightLayer j) (s.heightLayer k) := by
  refine fun j k hjk => disjoint_left.mpr fun x hj hk => hjk ?_
  obtain ⟨h, hj⟩ := mem_heightLayer_iff.mp hj
  obtain ⟨_, hk⟩ := mem_heightLayer_iff.mp hk
  exact_mod_cast hj.symm.trans hk

/-- The layer `0` consists of the minimal points. -/
@[simp]
theorem mem_heightLayer_zero_iff : x ∈ s.heightLayer 0 ↔ Minimal (· ∈ s) x := by
  simp [mem_heightLayer_iff, IsMin, Minimal]

/-- An order embedding carries the layers of a set to those of its image. -/
theorem heightLayer_image_orderEmbedding (e : α ↪o β) (s : Set α) (k : ℕ) :
    (e '' s).heightLayer k = e '' s.heightLayer k := by
  let f : s ≃o e '' s :=
    { Equiv.Set.image e s e.injective with map_rel_iff' := e.le_iff_le }
  -- The forward map of `Equiv.Set.image` is by definition `x ↦ ⟨e x, _⟩`.
  have h (x : s) : Order.height (⟨e x, mem_image_of_mem e x.property⟩ : e '' s) = Order.height x :=
    Order.height_orderIso f x
  ext y
  simp only [mem_heightLayer_iff, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hk⟩
    exact ⟨x, ⟨hx, (h ⟨x, hx⟩).symm.trans hk⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
    exact ⟨mem_image_of_mem e hx, (h ⟨x, hx⟩).trans hk⟩

/-- Exchanging the coordinates carries the layers of a subset of a product to those of its image. -/
theorem heightLayer_image_swap (s : Set (α × β)) (k : ℕ) :
    (Prod.swap '' s).heightLayer k = Prod.swap '' s.heightLayer k :=
  heightLayer_image_orderEmbedding OrderIso.prodComm.toOrderEmbedding s k

/-- Every point of a finite set has finite height in the set. -/
theorem Finite.height_lt_top (hs : s.Finite) (x : s) : Order.height x < ⊤ :=
  have := hs.fintype
  (Order.height_lt_card x).trans (ENat.natCast_lt_top _)

/-- If `k` is at most the height of a point `x` of `s` and this height is finite, then some point of
the layer `k` is at most `x`. -/
theorem exists_le_mem_heightLayer {x : s} (hx : Order.height x < ⊤) (hk : k ≤ Order.height x) :
    ∃ y ∈ s.heightLayer k, y ≤ x := by
  obtain hk | hk := hk.eq_or_lt
  · exact ⟨x, coe_mem_heightLayer_iff.mpr hk.symm, le_rfl⟩
  · obtain ⟨y, hyx, hy⟩ := (Order.coe_lt_height_iff hx).mp hk
    exact ⟨y, coe_mem_heightLayer_iff.mpr hy, hyx.le⟩

/-- The layers of a finite set cover it. -/
theorem Finite.iUnion_heightLayer (hs : s.Finite) : ⋃ k, s.heightLayer k = s := by
  refine (iUnion_subset fun k => heightLayer_subset s k).antisymm fun x hx => mem_iUnion.mpr ?_
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hs.height_lt_top ⟨x, hx⟩).ne
  exact ⟨k, mem_heightLayer_iff.mpr ⟨hx, hk.symm⟩⟩

/-- The `k`-th layer consists of the minimal points among those outside the layers before it. -/
theorem mem_heightLayer_iff_minimal :
    x ∈ s.heightLayer k ↔ Minimal (· ∈ s \ ⋃ j < k, s.heightLayer j) x := by
  have hmem (y : s) : (y : α) ∈ s \ ⋃ j < k, s.heightLayer j ↔ k ≤ Order.height y := by
    cases h : Order.height y <;> simp [h]
  constructor
  · intro hx
    obtain ⟨h, hk⟩ := mem_heightLayer_iff.mp hx
    have hmin := Order.height_eq_coe_iff_minimal_le_height.mp hk
    exact ⟨(hmem ⟨x, h⟩).mpr hmin.1, fun y hy hyx =>
      hmin.2 (y := ⟨y, hy.1⟩) ((hmem ⟨y, hy.1⟩).mp hy) hyx⟩
  · intro hx
    exact mem_heightLayer_iff.mpr ⟨hx.1.1, Order.height_eq_coe_iff_minimal_le_height.mpr
      ⟨(hmem ⟨x, hx.1.1⟩).mp hx.1, fun y hy hyx => hx.2 ((hmem y).mpr hy) hyx⟩⟩

end Preorder

/-- The layers of a subset of a partially ordered set are antichains. -/
theorem isAntichain_heightLayer [PartialOrder α] (s : Set α) (k : ℕ) :
    IsAntichain (· ≤ ·) (s.heightLayer k) := by
  intro x hx y hy hne hle
  obtain ⟨hxs, hx⟩ := mem_heightLayer_iff.mp hx
  obtain ⟨hys, hy⟩ := mem_heightLayer_iff.mp hy
  have hlt : (⟨x, hxs⟩ : s) < ⟨y, hys⟩ := Subtype.mk_lt_mk.mpr (hle.lt_of_ne hne)
  have := Order.height_strictMono hlt (hx ▸ ENat.natCast_lt_top k)
  exact this.ne (hx.trans hy.symm)

end Set
