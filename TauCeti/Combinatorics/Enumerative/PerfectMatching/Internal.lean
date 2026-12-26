/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Combinatorics.Enumerative.InvolutionTransversal

/-!
# Internal pairs of a perfect matching

A set of points spans at least `m` pairs precisely when the matching extends a
prescription on some `2 * m` of those points. This allows one to count matchings
with many internal pairs by a union bound using
`TauCeti.PerfectMatching.card_filter_extending`.
-/

public section

open Finset

namespace TauCeti.PerfectMatching

variable {α : Type*} (M : PerfectMatching α) {H : Finset α} {m : ℕ}

/-- From a union of at least `m` pairs one can select exactly `m` whole pairs. -/
theorem exists_subset_card_eq_two_mul_of_mapsTo (hH : ∀ x ∈ H, M.val x ∈ H)
    (hm : 2 * m ≤ #H) : ∃ T ⊆ H, #T = 2 * m ∧ ∀ x ∈ T, M.val x ∈ T := by
  classical
  induction m generalizing H with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #H)
    have hpair : ({a, M.val a} : Finset α) ⊆ H :=
      insert_subset ha (singleton_subset_iff.mpr (hH a ha))
    have hc := card_pair (M.apply_ne a).symm
    have hrest : 2 * m ≤ #(H \ {a, M.val a}) := by
      rw [card_sdiff_of_subset hpair, hc]
      omega
    obtain ⟨T, hT, ht, hclosed⟩ := ih
      (fun _ hx ↦ map_mem_sdiff_pair hH (fun x _ ↦ M.apply_apply x) ha hx) hrest
    refine ⟨T ∪ {a, M.val a}, union_subset (hT.trans sdiff_subset) hpair, ?_, ?_⟩
    · rw [card_union_of_disjoint (sdiff_disjoint.mono_left hT), ht, hc, Nat.mul_succ]
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ (hclosed x hx)
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp

variable [DecidableEq α]

/-- Spanning at least `m` pairs is equivalent to extending a perfect matching on
some `2 * m` points of `H`. The prescription can be counted independently of `M`. -/
theorem two_mul_le_card_filter_iff :
    2 * m ≤ #{x ∈ H | M.val x ∈ H} ↔
      ∃ T ⊆ H, #T = 2 * m ∧ ∃ Q : PerfectMatching T, ∀ x : T, M.val x = Q.val x := by
  constructor
  · intro hm
    have hclosed : ∀ x ∈ H.filter (fun y ↦ M.val y ∈ H),
        M.val x ∈ H.filter (fun y ↦ M.val y ∈ H) := by
      intro x hx
      rw [mem_filter] at hx
      simp [hx]
    obtain ⟨T, hT, ht, hmap⟩ := M.exists_subset_card_eq_two_mul_of_mapsTo hclosed hm
    let f : T → T := fun x ↦ ⟨M.val x, hmap x x.prop⟩
    have hf : Function.Involutive f := fun x ↦ Subtype.ext (M.apply_apply x)
    have hne : ∀ x, f x ≠ x := fun x h ↦ M.apply_ne x (congrArg Subtype.val h)
    refine ⟨T, hT.trans (filter_subset _ H), ht, ofInvolutive hf hne, fun x ↦ ?_⟩
    rw [ofInvolutive_apply]
  · rintro ⟨T, hT, ht, Q, hQ⟩
    rw [← ht]
    refine card_le_card fun x hx ↦ mem_filter.mpr ⟨hT hx, ?_⟩
    rw [hQ ⟨x, hx⟩]
    exact hT (Q.val ⟨x, hx⟩).prop

end TauCeti.PerfectMatching
