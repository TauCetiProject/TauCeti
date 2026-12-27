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

variable {α : Type*} (M : PerfectMatching α) {H : Finset α} {m : ℕ} [DecidableEq α]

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
    obtain ⟨T, hT, ht, hmap⟩ :=
      exists_subset_card_eq_two_mul_of_mapsTo hclosed
        (fun x _ ↦ M.apply_apply x) (fun x _ ↦ M.apply_ne x) hm
    let f : T → T := Subtype.map M.val hmap
    have hf : Function.Involutive f := Subtype.map_involutive hmap M.prop.involutive
    have hne : ∀ x, f x ≠ x := fun x h ↦ M.apply_ne x (congrArg Subtype.val h)
    refine ⟨T, hT.trans (filter_subset _ H), ht, ofInvolutive hf hne, fun x ↦ ?_⟩
    simp [ofInvolutive_apply, f]
  · rintro ⟨T, hT, ht, Q, hQ⟩
    rw [← ht]
    refine card_le_card fun x hx ↦ mem_filter.mpr ⟨hT hx, ?_⟩
    rw [hQ ⟨x, hx⟩]
    exact hT (Q.val ⟨x, hx⟩).prop

end TauCeti.PerfectMatching
