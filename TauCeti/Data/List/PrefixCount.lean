/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Vector.Basic

/-!
# Words of a given length that avoid a finite set of prefixes

Let `α` be a finite alphabet with `D` letters. A word `u` is a prefix of at most
`D ^ (m - u.length)` words of length `m`. So, for a finite set `S` of words with
`∑ u ∈ S, D ^ (m - u.length) < D ^ m`, some word of length `m` has no prefix in `S`.

## Main statements

* `List.exists_length_eq_forall_not_prefix_of_sum_lt_card_pow`: if
  `∑ u ∈ S, D ^ (m - u.length) < D ^ m`, then some word of length `m` has no prefix in `S`.
-/

public section

namespace List

variable {α : Type*} [Fintype α]

/-- Let `D` be the number of letters of `α`. If a finite set `S` of words satisfies
`∑ u ∈ S, D ^ (m - u.length) < D ^ m`, then some word of length `m` has no prefix in `S`. -/
theorem exists_length_eq_forall_not_prefix_of_sum_lt_card_pow {S : Finset (List α)} {m : ℕ}
    (h : ∑ u ∈ S, Fintype.card α ^ (m - u.length) < Fintype.card α ^ m) :
    ∃ w : List α, w.length = m ∧ ∀ u ∈ S, ¬u <+: w := by
  classical
  -- Each word of length `m` with a prefix `u ∈ S` is `u ++ v` for a word `v` of length
  -- `m - u.length`.
  let B : Finset (List α) := S.biUnion fun u ↦
    Finset.univ.image fun v : List.Vector α (m - u.length) ↦ u ++ v.toList
  have hB : B.card < (Finset.univ.image fun v : List.Vector α m ↦ v.toList).card := by
    rw [Finset.card_image_of_injective _ List.Vector.toList_injective, Finset.card_univ,
      card_vector]
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ ↦ ?_)).trans_lt h
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_vector])
  obtain ⟨w, hw, hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
  refine ⟨v.toList, v.toList_length, fun u hu ⟨t, ht⟩ ↦ hwB ?_⟩
  have htl : t.length = m - u.length := by
    have := congrArg List.length ht
    rw [length_append, v.toList_length] at this
    omega
  refine Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image.2 ⟨⟨t, htl⟩, Finset.mem_univ _, ?_⟩⟩
  rw [List.Vector.toList_mk, ht]

end List
