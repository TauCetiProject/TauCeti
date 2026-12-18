/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Multiset.Count
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Finset.Range

/-!
# Multisets compared through their counts

In a partial order, the number of elements of a multiset at most `a` splits into the multiplicity
of `a` and the number of elements below `a` (`Multiset.countP_le_eq_count_add_countP_lt`), and
dually above `a` (`Multiset.countP_ge_eq_count_add_countP_gt`). A multiset is determined by the
numbers of its elements at least `a`, for `a` ranging over its elements
(`Multiset.eq_of_forall_mem_countP_ge_eq`).

In particular, a multiset `s` of natural numbers is determined by its *initial counts*
`countP (· ≤ n) s`, the numbers of its elements of size at most `n`
(`Multiset.ext_countP_le`). Its sum is read off the complementary counts:
`s.sum = ∑_{k < B} countP (k < ·) s` for every bound `B` on the elements of `s`
(`Multiset.sum_eq_sum_range_countP_lt`), each element `x` being counted once for every `k < x`.

Suppose that `s` and `t` have the same cardinality and that, for every `n`, `t` has at least as many
elements of size at most `n` as `s` does. Then `t` is pointwise smaller than `s` after sorting, so
`t.sum ≤ s.sum`, and equality of the sums forces `s = t`
(`Multiset.eq_of_forall_countP_le_le_of_sum_le`).

This is the combinatorial step in comparing the degrees of homogeneous generators of two graded
polynomial algebras `A ⊆ B` of the same dimension: algebraic independence bounds the number of
generators of `A` of degree at most `n` by the corresponding number for `B`, and an independent
computation of the sums of the degrees then shows that the two multisets of degrees coincide
(`Multiset.eq_of_forall_countP_le_le_of_sum_le`). The same initial-count comparison also shows that
any multiset `s : Multiset ℕ` with `s.sum ≤ s.card * (s.card - 1) / 2` and
`s ≠ Multiset.range s.card` has strictly more than `k` elements below some `k`
(`Multiset.exists_lt_countP_lt_of_sum_le_of_ne_range`).
-/

public section

namespace Multiset

/-- The number of elements at most `a` is the multiplicity of `a` plus the number of elements
smaller than `a`. -/
theorem countP_le_eq_count_add_countP_lt {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableLE α] [DecidableLT α] (s : Multiset α) (a : α) :
    s.countP (· ≤ a) = s.count a + s.countP (· < a) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rcases eq_or_ne b a with rfl | hba
    · simp [ih, add_right_comm]
    · have hle : b ≤ a ↔ b < a := ⟨fun h ↦ h.lt_of_ne hba, le_of_lt⟩
      simp only [countP_cons, count_cons_of_ne hba.symm, ih, hle, add_assoc]

/-- The number of elements at least `a` is the multiplicity of `a` plus the number of elements
larger than `a`. -/
theorem countP_ge_eq_count_add_countP_gt {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableLE α] [DecidableLT α] (s : Multiset α) (a : α) :
    s.countP (a ≤ ·) = s.count a + s.countP (a < ·) :=
  countP_le_eq_count_add_countP_lt (α := αᵒᵈ) s a

/-- **A multiset in a linear order is determined by its upper counts.** If, for every element `a`
of `s` or `t`, the multisets `s` and `t` have the same number of elements at least `a`, then
`s = t`. -/
theorem eq_of_forall_mem_countP_ge_eq {α : Type*} [LinearOrder α] {s t : Multiset α}
    (h : ∀ a ∈ s + t, s.countP (a ≤ ·) = t.countP (a ≤ ·)) : s = t := by
  ext a
  by_cases ha : a ∈ s + t
  · -- Above `a`, the least element `b` of `s + t` past `a` turns `a < ·` into `b ≤ ·`.
    have hlt : s.countP (a < ·) = t.countP (a < ·) := by
      rcases ((s + t).toFinset.filter (a < ·)).eq_empty_or_nonempty with hU | hU
      · have hno (x : α) (hx : x ∈ s + t) : ¬a < x := fun hax ↦
          (Finset.notMem_empty x) (hU ▸ Finset.mem_filter.2 ⟨mem_toFinset.2 hx, hax⟩)
        rw [countP_eq_zero.2 fun x hx ↦ hno x (mem_add.2 (Or.inl hx)),
          countP_eq_zero.2 fun x hx ↦ hno x (mem_add.2 (Or.inr hx))]
      · obtain ⟨hbst, hab⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hU)
        have hiff (x : α) (hx : x ∈ s + t) : (a < x) = (_ ≤ x) := propext
          ⟨fun hax ↦ Finset.min'_le _ x (Finset.mem_filter.2 ⟨mem_toFinset.2 hx, hax⟩),
            hab.trans_le⟩
        rw [countP_congr rfl fun x hx ↦ hiff x (mem_add.2 (Or.inl hx)),
          countP_congr rfl fun x hx ↦ hiff x (mem_add.2 (Or.inr hx)),
          h _ (mem_toFinset.1 hbst)]
    have := h a ha
    rw [countP_ge_eq_count_add_countP_gt, countP_ge_eq_count_add_countP_gt, hlt] at this
    omega
  · rw [count_eq_zero.2 fun has ↦ ha (mem_add.2 (Or.inl has)),
      count_eq_zero.2 fun hat ↦ ha (mem_add.2 (Or.inr hat))]

/-- **A multiset of natural numbers is determined by its initial counts.** If, for every `n`, the
multisets `s` and `t` have the same number of elements of size at most `n`, then `s = t`. -/
theorem ext_countP_le {s t : Multiset ℕ}
    (h : ∀ n, s.countP (· ≤ n) = t.countP (· ≤ n)) : s = t :=
  eq_of_forall_mem_countP_ge_eq (α := ℕᵒᵈ) fun n _ ↦ h n

/-- **The sum of a multiset of natural numbers from its counts.** If every element of `s` is at
most `B`, then `s.sum` is the sum over `k < B` of the number of elements of `s` larger than `k`. -/
theorem sum_eq_sum_range_countP_lt {s : Multiset ℕ} {B : ℕ} (hs : ∀ x ∈ s, x ≤ B) :
    s.sum = ∑ k ∈ Finset.range B, s.countP (k < ·) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ B := hs a (mem_cons_self a s)
    rw [sum_cons, ih fun x hx ↦ hs x (mem_cons_of_mem hx)]
    simp only [countP_cons, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have : (Finset.range B).filter (· < a) = Finset.range a := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range, add_comm]

/-- **Equal sums and dominated initial counts force equality.** Let `s` and `t` be multisets of
natural numbers of the same cardinality such that, for every `n`, `t` has at least as many
elements of size at most `n` as `s`. If `s.sum ≤ t.sum`, then `s = t`. -/
theorem eq_of_forall_countP_le_le_of_sum_le {s t : Multiset ℕ} (hcard : card s = card t)
    (h : ∀ n, s.countP (· ≤ n) ≤ t.countP (· ≤ n)) (hsum : s.sum ≤ t.sum) : s = t := by
  -- The number of elements larger than `k` is the cardinality minus the initial count.
  have hcompl (u : Multiset ℕ) (k : ℕ) : u.countP (k < ·) + u.countP (· ≤ k) = card u := by
    rw [card_eq_countP_add_countP (· ≤ k) u, add_comm]
    simp only [not_le]
  set B := s.sum + t.sum
  have hsB : ∀ x ∈ s, x ≤ B := fun x hx ↦ (le_sum_of_mem hx).trans (Nat.le_add_right _ _)
  have htB : ∀ x ∈ t, x ≤ B := fun x hx ↦ (le_sum_of_mem hx).trans (Nat.le_add_left _ _)
  have hle : ∀ k ∈ Finset.range B, t.countP (k < ·) ≤ s.countP (k < ·) := fun k _ ↦ by
    have := h k
    have := hcompl s k
    have := hcompl t k
    omega
  have heq : ∀ k ∈ Finset.range B, t.countP (k < ·) = s.countP (k < ·) :=
    (Finset.sum_eq_sum_iff_of_le hle).1 <| le_antisymm (Finset.sum_le_sum hle) <| by
      rw [← sum_eq_sum_range_countP_lt hsB, ← sum_eq_sum_range_countP_lt htB]
      exact hsum
  refine ext_countP_le fun k ↦ ?_
  rcases lt_or_ge k B with hk | hk
  · have := heq k (Finset.mem_range.2 hk)
    have := hcompl s k
    have := hcompl t k
    omega
  · rw [countP_eq_card.2 fun x hx ↦ (hsB x hx).trans hk,
      countP_eq_card.2 fun x hx ↦ (htB x hx).trans hk, hcard]

/-- If a multiset `s : Multiset ℕ` has sum at most `s.card * (s.card - 1) / 2` and is not
`Multiset.range s.card`, then some `k : ℕ` has strictly more than `k` elements of `s` below
`k`. -/
theorem exists_lt_countP_lt_of_sum_le_of_ne_range {s : Multiset ℕ}
    (hsum : s.sum ≤ s.card * (s.card - 1) / 2) (hne : s ≠ Multiset.range s.card) :
    ∃ k : ℕ, k < s.countP (· < k) := by
  by_contra! hle
  refine hne (eq_of_forall_countP_le_le_of_sum_le (card_range s.card).symm (fun m ↦ ?_) ?_)
  · have hrc : (range s.card).countP (· ≤ m) = min s.card (m + 1) := by
      rw [← Finset.range_val, countP_eq_card_filter, ← Finset.filter_val, ← Finset.card_def]
      have hf : (Finset.range s.card).filter (· ≤ m) = Finset.range (min s.card (m + 1)) := by
        simpa [one_mul, Nat.div_one] using
          Finset.filter_range_mul_le (h := s.card) (c := 1) (m := m) one_pos
      rw [hf, Finset.card_range]
    have hslt : s.countP (· ≤ m) = s.countP (· < m + 1) :=
      countP_congr rfl fun _ _ ↦ propext Nat.lt_add_one_iff.symm
    rw [hrc, hslt]
    exact le_min (countP_le_card _ s) (hle (m + 1))
  · have hsr : (range s.card).sum = ∑ i ∈ Finset.range s.card, i := by
      simp [Finset.sum_eq_multiset_sum, Finset.range_val]
    rw [hsr, Finset.sum_range_id]
    exact hsum

end Multiset
