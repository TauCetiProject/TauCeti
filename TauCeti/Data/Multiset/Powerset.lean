/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Data.Multiset.Powerset
import Mathlib.Tactic.Ring
import TauCeti.Data.Multiset.Bind

/-!
# Counting sub-multisets

`Multiset.powersetCard n s` lists the sub-multisets of `s` of cardinality `n`, one for each choice
of `n` of the copies of elements in `s`, so a sub-multiset may occur several times. This file counts
the occurrences of a sub-multiset without repetition
(`Multiset.count_powersetCard_of_nodup`): it is the number of ways to choose one copy in `s` of each
of its elements. It also describes the sub-multisets of a sum `s + t`, and their products, through
those of `s` and `t` (`Multiset.powersetCard_add`, `Multiset.map_prod_powersetCard_add`). Since
`Multiset.powersetCard n s` is nonempty for `n ≤ card s`, every multiset has sub-multisets of each
smaller cardinality (`Multiset.exists_le_card_eq`).
-/

public section

namespace Multiset

variable {α : Type*}

/-- **Sub-multisets of a sum.** A sub-multiset of cardinality `n` of `s + t` is a sub-multiset of
`s` of cardinality `i` together with one of `t` of cardinality `j`, for `i + j = n`. -/
theorem powersetCard_add (n : ℕ) (s t : Multiset α) :
    (s + t).powersetCard n = ∑ p ∈ Finset.antidiagonal n,
      (s.powersetCard p.1 ×ˢ t.powersetCard p.2).map fun x ↦ x.1 + x.2 := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    rw [zero_add, Finset.sum_eq_single (0, n)]
    · simp [← Multiset.cons_zero]
    · rintro ⟨_ | i, j⟩ hij hne
      · simp_all
      · simp [powersetCard_zero_right]
    · simp
  | cons a s ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [cons_add, powersetCard_cons, ih, Finset.Nat.sum_antidiagonal_succ,
        powersetCard_zero_left, add_product, Multiset.map_add, Finset.sum_add_distrib, add_assoc]
      rw [← coe_mapAddMonoidHom (cons a), map_sum]
      simp only [coe_mapAddMonoidHom, map_map, Function.comp_def, ← cons_add]
      congr! 3 with p
      rw [← map_id (t.powersetCard p.2), ← prodMap_map_product, map_map]
      simp

/-- **Products of sub-multisets of a sum.** The products of the `n`-element sub-multisets of
`s + t` are the products `x * y` with `x` the product of an `i`-element sub-multiset of `s` and `y`
that of a `j`-element sub-multiset of `t`, for `i + j = n`. -/
theorem map_prod_powersetCard_add {M : Type*} [CommMonoid M] (n : ℕ) (s t : Multiset M) :
    ((s + t).powersetCard n).map prod = ∑ p ∈ Finset.antidiagonal n,
      ((s.powersetCard p.1).map prod ×ˢ (t.powersetCard p.2).map prod).map fun x ↦ x.1 * x.2 := by
  rw [powersetCard_add, ← coe_mapAddMonoidHom, map_sum]
  simp [← prodMap_map_product]

/-- A multiset with at least `n` entries has a sub-multiset with exactly `n` entries. -/
theorem exists_le_card_eq {s : Multiset α} {n : ℕ} (h : n ≤ card s) : ∃ t ≤ s, card t = n := by
  obtain ⟨t, ht⟩ := card_pos_iff_exists_mem.mp ((card_powersetCard n s).symm ▸ Nat.choose_pos h)
  exact ⟨t, (mem_powersetCard.mp ht).1, (mem_powersetCard.mp ht).2⟩

variable [DecidableEq α]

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
