/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Data.Multiset.Powerset
import Mathlib.Tactic.Ring

/-!
# Counting sub-multisets

`Multiset.powersetCard n s` lists the sub-multisets of `s` of cardinality `n`, one for each choice
of `n` of the copies of elements in `s`, so a sub-multiset may occur several times. This file counts
the occurrences of a sub-multiset without repetition
(`Multiset.count_powersetCard_of_nodup`): it is the number of ways to choose one copy in `s` of each
of its elements.
-/

public section

namespace Multiset

variable {α : Type*} [DecidableEq α]

/-- **Counting sub-multisets.** A multiset `t` without repetition occurs in the multiset of
sub-multisets of `s` of cardinality `card t` exactly `∏_{a ∈ t} count a s` times: one occurrence for
each choice of a copy in `s` of every element of `t`. -/
theorem count_powersetCard_of_nodup {t : Multiset α} (ht : t.Nodup) (s : Multiset α) :
    (s.powersetCard (card t)).count t = (t.map fun a ↦ s.count a).prod := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    obtain rfl | ht0 := eq_or_ne t 0
    · simp
    obtain ⟨n, hn⟩ : ∃ n, card t = n + 1 := ⟨card t - 1, by have := card_pos.2 ht0; omega⟩
    obtain ⟨a, ha⟩ := exists_mem_of_ne_zero ht0
    rw [hn, powersetCard_zero_right, count_zero]
    exact (prod_eq_zero (mem_map.2 ⟨a, ha, count_zero a⟩)).symm
  | cons a s ih =>
    obtain rfl | ht0 := eq_or_ne t 0
    · simp
    obtain ⟨n, hn⟩ : ∃ n, card t = n + 1 := ⟨card t - 1, by have := card_pos.2 ht0; omega⟩
    rw [hn, powersetCard_cons, count_add, ← hn, ih ht]
    by_cases hat : a ∈ t
    · -- Write `t = a ::ₘ t'`: a copy of `t` in `a ::ₘ s` either avoids the new copy of `a`, or
      -- uses it and completes it by a copy of `t'` in `s`.
      obtain ⟨t', rfl⟩ := exists_cons_of_mem hat
      obtain ⟨hat', hnd'⟩ := nodup_cons.1 ht
      obtain rfl : card t' = n := by simpa using hn
      rw [count_map_eq_count' _ _ fun _ _ h ↦ (cons_inj_right a).1 h, ih hnd', map_cons, map_cons,
        prod_cons, prod_cons, count_cons_self,
        map_congr rfl fun c hc ↦ count_cons_of_ne (ne_of_mem_of_not_mem hc hat') s]
      ring
    · -- Every sub-multiset through the new copy of `a` contains `a`, so it is not `t`.
      rw [count_eq_zero.2 fun hmem ↦ ?_, add_zero]
      · exact congrArg prod
          (map_congr rfl fun c hc ↦ (count_cons_of_ne (ne_of_mem_of_not_mem hc hat) s).symm)
      obtain ⟨v, _, hv⟩ := mem_map.1 hmem
      exact hat (hv ▸ mem_cons_self a v)

end Multiset
