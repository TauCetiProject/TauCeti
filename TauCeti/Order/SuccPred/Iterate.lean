/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Iterate
public import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.SuccPred

/-!
# Comparing iterated successors

In a successor order, `succ^[n] a` is the element `n` steps above `a`. This file compares such
iterates and characterizes membership in the iterated successor orbit
`Set.range (fun n => succ^[n] a)`. Away from maximal elements, applying the same number of further
steps preserves and reflects the order, and an element at least `n` steps above `a` lies strictly
above every iterate `succ^[m] a` with `m < n`. An element `b ≥ a` that is none of
`a, succ a, …, succ^[n - 1] a` lies at least `n` steps above `a`; consequently the iterated
successor orbit of `a` is downward closed above `a` and closed under taking predecessors above `a`.
The orbit has a greatest element exactly when one of the iterates is maximal.

In a locally finite linear order, `b ≥ a` is reached from `a` after as many steps as
`Finset.Ico a b` has elements, and the iterates up to that one enumerate `Finset.Icc a b` without
repetition. The same holds for iterated predecessors, with `Finset.Ioc` in place of `Finset.Ico`.

These comparisons measure how far apart two elements of a discrete order are, up to a bound, as in
the Ehrenfeucht–Fraïssé analysis of discrete linear orders.
-/

public section

namespace Order

variable {α : Type*}

/-- If `b` lies at least `n` successor steps above `a`, then every iterate `succ^[m] a` with `m < n`
that is not maximal lies strictly below any number of steps above `b`. -/
theorem succ_iterate_lt_succ_iterate_of_succ_iterate_le [Preorder α] [SuccOrder α] {a b : α}
    {n m : ℕ} (h : succ^[n] a ≤ b) (hm : m < n) (ha : ¬IsMax (succ^[m] a)) (k : ℕ) :
    succ^[m] a < succ^[k] b :=
  calc succ^[m] a < succ^[m + 1] a := by
        rw [Function.iterate_succ_apply']
        exact lt_succ_of_not_isMax ha
    _ ≤ succ^[n] a := succ_mono.monotone_iterate_of_le_map (le_succ a) hm
    _ ≤ succ^[k] b := h.trans (le_succ_iterate k b)

/-- In a linear order, taking `k` further successor steps on both sides preserves and reflects the
order, provided each of the `k` steps on the left-hand side starts at a non-maximal element, that
is, none of `succ^[m] a, …, succ^[m + k - 1] a` is maximal. -/
theorem succ_iterate_add_le_succ_iterate_add_iff [LinearOrder α] [SuccOrder α] {a b : α}
    (m n k : ℕ) (ha : ∀ j < k, ¬IsMax (succ^[m + j] a)) :
    succ^[m + k] a ≤ succ^[n + k] b ↔ succ^[m] a ≤ succ^[n] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply',
      Function.iterate_succ_apply', succ_le_succ_iff_of_not_isMax (ha k k.lt_succ_self),
      ih fun j hj => ha j (hj.trans k.lt_succ_self)]

/-- An element `b ≥ a` that is none of `a, succ a, …, succ^[n - 1] a` lies at least `n` successor
steps above `a`. -/
theorem succ_iterate_le_of_forall_ne [PartialOrder α] [SuccOrder α] {a b : α} (hab : a ≤ b)
    {n : ℕ} (hne : ∀ k < n, succ^[k] a ≠ b) : succ^[n] a ≤ b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact succ_le_of_lt ((ih fun k hk => hne k (by omega)).lt_of_ne (hne n n.lt_succ_self))

section LocallyFiniteOrder

variable [LinearOrder α] [SuccOrder α] [LocallyFiniteOrder α] {a b : α}

/-- Taking as many successor steps from `a` as `Finset.Ico a b` has elements leads to `b ≥ a`. -/
@[to_dual (attr := simp)
/-- Taking as many predecessor steps from `a` as `Finset.Ioc b a` has elements leads to
`b ≤ a`. -/]
theorem succ_iterate_card_Ico (h : a ≤ b) : succ^[(Finset.Ico a b).card] a = b := by
  induction hn : (Finset.Ico a b).card generalizing a with
  | zero => exact h.antisymm (by simpa using hn)
  | succ n ih =>
    have hab : a < b := by simpa using Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    -- `Finset.insert_Ico_succ_left_eq_Ico` is not translated by `to_dual`, its `Set` version is.
    have hins : insert a (Finset.Ico (succ a) b) = Finset.Ico a b :=
      Finset.coe_injective (by simpa using Set.insert_Ico_succ_left_eq_Ico hab)
    rw [← hins, Finset.card_insert_of_notMem (by simp [hab.not_isMax]),
      Nat.add_right_cancel_iff] at hn
    rw [Function.iterate_succ_apply, ih (succ_le_of_lt hab) hn]

/-- For `a ≤ b`, at most as many successor steps from `a` as `Finset.Ico a b` has elements stay in
`Finset.Icc a b`. -/
@[to_dual
/-- For `b ≤ a`, at most as many predecessor steps from `a` as `Finset.Ioc b a` has elements stay in
`Finset.Icc b a`. -/]
theorem succ_iterate_mem_Icc (h : a ≤ b) {j : ℕ} (hj : j ≤ (Finset.Ico a b).card) :
    succ^[j] a ∈ Finset.Icc a b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj
  refine Finset.mem_Icc.2 ⟨le_succ_iterate j a, (le_succ_iterate k _).trans_eq ?_⟩
  rw [← Function.iterate_add_apply, ← hk, succ_iterate_card_Ico h]

/-- The successor iterates of `a` up to `b ≥ a` are the elements of `Finset.Icc a b`. -/
@[to_dual
/-- The predecessor iterates of `a` down to `b ≤ a` are the elements of `Finset.Icc b a`. -/]
theorem image_succ_iterate_range (h : a ≤ b) :
    (Finset.range ((Finset.Ico a b).card + 1)).image (fun j => succ^[j] a) = Finset.Icc a b := by
  ext i
  simp only [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact succ_iterate_mem_Icc h hj
  · intro hi
    obtain ⟨hai, hib⟩ := Finset.mem_Icc.1 hi
    exact ⟨_, Finset.card_le_card (Finset.Ico_subset_Ico_right hib), succ_iterate_card_Ico hai⟩

/-- The successor iterates of `a` up to `b` are pairwise distinct. -/
@[to_dual /-- The predecessor iterates of `a` down to `b` are pairwise distinct. -/]
theorem injOn_succ_iterate_range (a b : α) :
    Set.InjOn (fun j => succ^[j] a) (Finset.range ((Finset.Ico a b).card + 1)) := by
  rcases le_total a b with h | h
  · rw [← Finset.card_image_iff, image_succ_iterate_range h, Finset.card_range,
      ← Finset.insert_right_Ico h, Finset.card_insert_of_notMem (by simp)]
  · simp [Finset.Ico_eq_empty_of_le h]

end LocallyFiniteOrder

end Order

namespace TauCeti.Order

open _root_.Order

/-- The iterated successor range of `a` is downward closed above `a`: if `a ≤ b ≤ c` and `c` lies
in the iterated successor range of `a`, then so does `b`. -/
theorem mem_range_succ_iterate_of_le_of_mem {α : Type*} [PartialOrder α] [SuccOrder α]
    {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ∈ Set.range (fun n : ℕ => succ^[n] a)) :
    b ∈ Set.range (fun n : ℕ => succ^[n] a) := by
  obtain ⟨n, rfl⟩ := hc
  rcases eq_or_lt_of_le hbc with rfl | hlt
  · exact ⟨n, rfl⟩
  · by_contra hmem
    exact hlt.not_ge (succ_iterate_le_of_forall_ne hab fun k _ hk => hmem ⟨k, hk⟩)

/-- For `b ≥ a`, `succ b` lies in the iterated successor range of `a` if and only if `b` does. -/
theorem succ_mem_range_succ_iterate_iff {α : Type*} [PartialOrder α] [SuccOrder α] {a b : α}
    (hab : a ≤ b) :
    succ b ∈ Set.range (fun n : ℕ => succ^[n] a) ↔
      b ∈ Set.range (fun n : ℕ => succ^[n] a) :=
  ⟨mem_range_succ_iterate_of_le_of_mem hab (le_succ b),
    fun ⟨n, hn⟩ => ⟨n + 1, hn ▸ Function.iterate_succ_apply' _ _ _⟩⟩

/-- The iterated successor range of `a` has a greatest element if and only if some iterate
`succ^[n] a` is maximal. -/
theorem exists_isGreatest_range_succ_iterate_iff {α : Type*} [Preorder α] [SuccOrder α]
    {a : α} :
    (∃ b, IsGreatest (Set.range (fun n : ℕ => succ^[n] a)) b) ↔ ∃ n : ℕ, IsMax (succ^[n] a) := by
  refine ⟨?_, fun ⟨n, hn⟩ => ⟨_, ⟨n, rfl⟩, ?_⟩⟩
  · rintro ⟨b, ⟨n, rfl⟩, hmax⟩
    refine ⟨n, max_of_succ_le ?_⟩
    rw [← Function.iterate_succ_apply' succ]
    exact hmax ⟨n + 1, rfl⟩
  · rintro _ ⟨m, rfl⟩
    have hmono := succ_mono.monotone_iterate_of_le_map (le_succ a)
    rcases le_total m n with hmn | hnm
    · exact hmono hmn
    · exact hn (hmono hnm)

end TauCeti.Order
