/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Fibre sizes

Given a finset `t`, a map `g` and a target size `d b` for each fibre `{i ∈ t | g i = b}` that is
at most the size of that fibre, choosing `d b` elements in each fibre gives a subset `s ⊆ t` with
exactly `d b` elements over each `b`. This realizes a sub-multiset of the multiset of values of
`g` on `t` by a set of indices; for instance, a multiset of eigenvalues counted with multiplicity
dominated by the eigenvalue list is the list of eigenvalues over some set of indices.

Conversely, the fibre sizes of a map `π : β → α` are pinned down by the sizes of the preimages of
the `k`-element subsets of `α` for a single `0 < k < |α|`: two points `y`, `z` are completed to
`k`-sets by one `(k - 1)`-set avoiding both, so equal preimage sizes force equal fibre sizes over
`y` and `z`. In particular a map whose preimage of every `k`-set has `k` elements is a bijection;
this recognises the maps of `k`-subsets induced by permutations.

## Main results

* `Finset.exists_subset_card_filter_eq`: a subset of `t` with `d b` elements in the fibre of `g`
  over each `b`, when `d b` is at most the size of the fibre of `t`.
* `Function.bijective_of_forall_card_filter_apply_mem_eq`: for `0 < k < |α|`, a map `π : β → α`
  that maps exactly `k` elements into each `k`-subset of `α` is bijective.
-/

public section

namespace Finset

/-- **Prescribed fibre sizes.** If, for every `b`, `d b` is at most the number of elements of `t`
in the fibre of `g` over `b`, then some `s ⊆ t` has exactly `d b` elements in each fibre. -/
theorem exists_subset_card_filter_eq {ι β : Type*} [DecidableEq β] {t : Finset ι} {g : ι → β}
    {d : β → ℕ} (hd : ∀ b, d b ≤ #{i ∈ t | g i = b}) :
    ∃ s ⊆ t, ∀ b, #{i ∈ s | g i = b} = d b := by
  classical
  choose u hut hu using fun b ↦ exists_subset_card_eq (hd b)
  have hmem {b : β} {i : ι} (hi : i ∈ u b) : i ∈ t ∧ g i = b := mem_filter.1 (hut b hi)
  refine ⟨(t.image g).biUnion u, biUnion_subset.2 fun b _ i hi ↦ (hmem hi).1, fun b ↦ ?_⟩
  rw [← hu b]
  congr 1
  ext i
  simp only [mem_filter, mem_biUnion, mem_image]
  constructor
  · rintro ⟨⟨b', -, hi⟩, hgi⟩
    obtain rfl : b' = b := (hmem hi).2.symm.trans hgi
    exact hi
  · intro hi
    exact ⟨⟨b, ⟨i, hmem hi⟩, hi⟩, (hmem hi).2⟩

end Finset

open Finset in
/-- **Maps with uniform preimage sizes are bijective.** Let `0 < k < |α|`. If, for every
`k`-element subset `s` of `α`, exactly `k` elements of `β` are mapped into `s` by `π`, then `π`
is a bijection. -/
theorem Function.bijective_of_forall_card_filter_apply_mem_eq {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] {π : β → α} {k : ℕ} (hk : 0 < k) (hkα : k < Fintype.card α)
    (h : ∀ s : Finset α, #s = k → #{b | π b ∈ s} = k) : Function.Bijective π := by
  -- The preimage of `s` is the union of the fibres over the points of `s`.
  have hsum (s : Finset α) : #{b | π b ∈ s} = ∑ y ∈ s, #{b | π b = y} := by
    rw [card_eq_sum_card_fiberwise (s := ({b | π b ∈ s} : Finset β)) (t := s) (f := π)
      fun b hb ↦ (mem_filter.mp hb).2]
    refine sum_congr rfl fun y hy ↦ congrArg card (Finset.ext fun b ↦ ?_)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hb ↦ ⟨hb ▸ hy, hb⟩⟩
  -- Two fibres have the same size: complete both points by one `(k - 1)`-set avoiding them.
  have hconst (y z : α) : #{b | π b = y} = #{b | π b = z} := by
    rcases eq_or_ne y z with rfl | hyz
    · rfl
    obtain ⟨T, hT, hTk⟩ := exists_subset_card_eq (s := (univ.erase y).erase z) (n := k - 1) (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, mem_univ z⟩),
        card_erase_of_mem (mem_univ y), card_univ]
      omega)
    have hyT : y ∉ T := fun hy ↦ by simpa using hT hy
    have hzT : z ∉ T := fun hz ↦ by simpa using hT hz
    have hy := h (insert y T) (by rw [card_insert_of_notMem hyT, hTk]; omega)
    have hz := h (insert z T) (by rw [card_insert_of_notMem hzT, hTk]; omega)
    rw [hsum, sum_insert hyT] at hy
    rw [hsum, sum_insert hzT] at hz
    omega
  -- Summing over one `k`-set, the common fibre size `m` satisfies `k * m = k`, so `m = 1`.
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k)
    (by rw [card_univ]; omega)
  obtain ⟨y₀, -⟩ := card_pos.mp (hs ▸ hk)
  have hone (y : α) : #{b | π b = y} = 1 := by
    have hks := h s hs
    rw [hsum, sum_const_nat fun z _ ↦ hconst z y₀, hs] at hks
    rw [hconst y y₀]
    exact (Nat.mul_eq_left hk.ne').mp hks
  refine Function.bijective_iff_existsUnique _ |>.mpr fun y ↦ ?_
  obtain ⟨b, hb⟩ := card_eq_one.mp (hone y)
  have hmem (c : β) : π c = y ↔ c = b := by simpa using congrArg (c ∈ ·) hb
  exact ⟨b, (hmem b).mpr rfl, fun c hc ↦ (hmem c).mp hc⟩
