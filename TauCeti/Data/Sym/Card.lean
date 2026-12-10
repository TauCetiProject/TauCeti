/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Edge sets of complete graphs on finite sets

For a finite set `s`, the image `s.offDiag.image Sym2.mk.uncurry` is the set of unordered pairs of
distinct elements of `s`, that is, the edge set of the complete graph on `s`. Mathlib gives its
cardinality `(#s).choose 2` (`Sym2.card_image_offDiag`). This file shows that the edge sets of
the complete graphs on `s` and `t` meet in the edge set of the complete graph on `s ∩ t`, and it
bounds the number of `k`-element subsets of `u` whose edge set meets the edge set of a fixed set
`s`: each of them contains a pair of elements of `s`, and at most `binom(#u - 2, k - 2)` of them
contain a given pair.

## Main statements

* `Sym2.image_offDiag_inter`: the edge set of the complete graph on `s ∩ t` is the intersection
  of the edge sets of the complete graphs on `s` and `t`.
* `Finset.card_filter_not_disjoint_image_offDiag_le`: at most
  `binom(#s, 2) · binom(#u - 2, k - 2)` edge sets of complete graphs on `k`-element subsets of
  `u` meet the edge set of the complete graph on `s`.
-/

public section

open Finset

namespace Sym2

variable {α : Type*} [DecidableEq α]

/-- The unordered pairs of distinct elements of `s ∩ t` are the unordered pairs that come both
from distinct elements of `s` and from distinct elements of `t`. -/
theorem image_offDiag_inter (s t : Finset α) :
    (s ∩ t).offDiag.image Sym2.mk.uncurry =
      s.offDiag.image Sym2.mk.uncurry ∩ t.offDiag.image Sym2.mk.uncurry := by
  ext z
  induction z using Sym2.ind with
  | _ x y => aesop

end Sym2

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- Consider the edge sets `t.offDiag.image Sym2.mk.uncurry` of the complete graphs on the
`k`-element subsets `t` of `u`. At most `binom(#s, 2) · binom(#u - 2, k - 2)` of them meet the edge
set of the complete graph on `s`. -/
theorem card_filter_not_disjoint_image_offDiag_le {u s : Finset α} {k : ℕ} :
    #{f ∈ (u.powersetCard k).image (fun t ↦ t.offDiag.image Sym2.mk.uncurry) |
        ¬Disjoint (s.offDiag.image Sym2.mk.uncurry) f} ≤
      (#s).choose 2 * (#u - 2).choose (k - 2) := by
  -- An edge set that meets the one of `s` comes from a set `t` that contains a pair `p` of
  -- elements of `s`.
  have hsub : {f ∈ (u.powersetCard k).image (fun t ↦ t.offDiag.image Sym2.mk.uncurry) |
      ¬Disjoint (s.offDiag.image Sym2.mk.uncurry) f} ⊆
      ((s ∩ u).powersetCard 2).biUnion fun p ↦
        {t ∈ u.powersetCard k | p ⊆ t}.image (fun t ↦ t.offDiag.image Sym2.mk.uncurry) := by
    intro f hf
    obtain ⟨hf, hdisj⟩ := mem_filter.1 hf
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
    obtain ⟨z, hz⟩ := not_disjoint_iff_nonempty_inter.1 hdisj
    rw [← Sym2.image_offDiag_inter, mem_image] at hz
    obtain ⟨⟨x, y⟩, hxy, -⟩ := hz
    rw [mem_offDiag, mem_inter, mem_inter] at hxy
    have htu := (mem_powersetCard.1 ht).1
    refine mem_biUnion.2 ⟨{x, y}, mem_powersetCard.2 ⟨?_, card_pair hxy.2.2⟩,
      mem_image.2 ⟨t, mem_filter.2 ⟨ht, ?_⟩, rfl⟩⟩
    · exact insert_subset (mem_inter.2 ⟨hxy.1.1, htu hxy.1.2⟩)
        (singleton_subset_iff.2 (mem_inter.2 ⟨hxy.2.1.1, htu hxy.2.1.2⟩))
    · exact insert_subset hxy.1.2 (singleton_subset_iff.2 hxy.2.1.2)
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ ((#u - 2).choose (k - 2))
    fun p hp ↦ card_image_le.trans ?_).trans ?_)
  · -- The sets `t` of `k` elements of `u` that contain the pair `p`.
    obtain ⟨hpu, hp2⟩ := mem_powersetCard.1 hp
    rcases le_or_gt 2 k with hk | hk
    · rw [card_filter_powersetCard_subset p u k (hpu.trans inter_subset_right) (by omega), hp2]
    · rw [filter_eq_empty_iff.2 fun t ht hpt ↦ by
        have := card_le_card hpt
        rw [hp2, (mem_powersetCard.1 ht).2] at this
        omega, card_empty]
      exact Nat.zero_le _
  · rw [card_powersetCard]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (card_le_card inter_subset_left))

end Finset
