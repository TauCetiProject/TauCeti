/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Nat

/-!
# Weak records of a sequence

A positive time `j` is a *weak record* of a sequence `S : ℕ → α` in an ordered type if `S j` is at
least every earlier value `S l`, `l < j`. This file defines `TauCeti.weakRecordCount S k`, the
number of weak records at the times `1, …, k`, and shows how it behaves when the sequence is
restarted at a time at which it is at least all its earlier values. In particular, the count drops
by one when the sequence is restarted at its first weak record.

Time `0` is never counted, although it satisfies the condition vacuously.

## Main declarations

* `TauCeti.weakRecordCount`: the number of weak records at positive times up to `k`.
* `TauCeti.weakRecordCount_succ`: the recursion in `k`.
* `TauCeti.weakRecordCount_eq_zero_iff`: there is no weak record as long as the sequence is below
  its starting value.
* `TauCeti.weakRecordCount_add`: the count from a weak record on.
* `TauCeti.weakRecordCount_add_of_first`: the count from the first weak record on.
-/

public section

open Finset

namespace TauCeti

variable {α β : Type*}

section LE

variable [LE α] [DecidableLE α]

/-- The number of times `1 ≤ j ≤ k` at which `S` has a weak record: `S l ≤ S j` for all `l < j`. -/
def weakRecordCount (S : ℕ → α) (k : ℕ) : ℕ :=
  ((Icc 1 k).filter fun j ↦ ∀ l < j, S l ≤ S j).card

theorem weakRecordCount_def (S : ℕ → α) (k : ℕ) :
    weakRecordCount S k = ((Icc 1 k).filter fun j ↦ ∀ l < j, S l ≤ S j).card := (rfl)

@[simp] theorem weakRecordCount_zero (S : ℕ → α) : weakRecordCount S 0 = 0 := by
  simp [weakRecordCount_def]

theorem weakRecordCount_succ (S : ℕ → α) (k : ℕ) :
    weakRecordCount S (k + 1) =
      weakRecordCount S k + if ∀ l ≤ k, S l ≤ S (k + 1) then 1 else 0 := by
  simp only [weakRecordCount_def, ← insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 k),
    filter_insert, Order.lt_add_one_iff]
  split_ifs <;> simp

/-- There are at most `k` weak records at the times `1, …, k`. -/
theorem weakRecordCount_le (S : ℕ → α) (k : ℕ) : weakRecordCount S k ≤ k := by
  rw [weakRecordCount_def]
  exact (card_filter_le _ _).trans (by simp)

theorem weakRecordCount_mono (S : ℕ → α) : Monotone (weakRecordCount S) :=
  monotone_nat_of_le_succ fun k ↦ by rw [weakRecordCount_succ]; exact Nat.le_add_right _ _

/-- An order embedding of the values does not change the weak records. -/
theorem _root_.OrderEmbedding.weakRecordCount_comp [LE β] [DecidableLE β] (f : α ↪o β) (S : ℕ → α)
    (k : ℕ) : weakRecordCount (fun i ↦ f (S i)) k = weakRecordCount S k := by
  simp only [weakRecordCount_def, f.map_rel_iff]

end LE

section Preorder

variable [Preorder α] [DecidableLE α] {S : ℕ → α} {t k : ℕ}

/-- There is no weak record as long as the sequence stays below its starting value. -/
theorem weakRecordCount_eq_zero (h : ∀ j, 0 < j → j ≤ k → S j < S 0) :
    weakRecordCount S k = 0 := by
  rw [weakRecordCount_def, card_filter_eq_zero_iff]
  intro j hj hrec
  rw [mem_Icc] at hj
  exact (h j hj.1 hj.2).not_ge (hrec 0 hj.1)

/-- In a linear order there is no weak record up to time `k` exactly when the sequence is below its
starting value at the times `1, …, k`. -/
theorem weakRecordCount_eq_zero_iff {α : Type*} [LinearOrder α] {S : ℕ → α} {k : ℕ} :
    weakRecordCount S k = 0 ↔ ∀ j, 0 < j → j ≤ k → S j < S 0 := by
  refine ⟨fun h j ↦ ?_, weakRecordCount_eq_zero⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hjk
    by_contra! hle
    rw [weakRecordCount_def, card_filter_eq_zero_iff] at h
    refine h j (mem_Icc.2 ⟨hj, hjk⟩) fun l hl ↦ ?_
    rcases l.eq_zero_or_pos with rfl | hl0
    exacts [hle, (ih l hl hl0 (hl.le.trans hjk)).le.trans hle]

/-- **Restarting at a weak record.** If `S t` is at least all the earlier values of `S`, the weak
records of `S` up to `t + k` are those up to `t` and the weak records up to `k` of the sequence
restarted at `t`. -/
theorem weakRecordCount_add (h : ∀ j < t, S j ≤ S t) (k : ℕ) :
    weakRecordCount S (t + k) = weakRecordCount S t + weakRecordCount (fun i ↦ S (t + i)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hiff : (∀ l ≤ t + k, S l ≤ S (t + k + 1)) ↔ ∀ l ≤ k, S (t + l) ≤ S (t + (k + 1)) := by
      refine ⟨fun h' l hl ↦ h' (t + l) (by lia), fun h' l hl ↦ ?_⟩
      rcases lt_or_ge l t with hlt | hge
      · exact (h l hlt).trans (h' 0 k.zero_le)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hge
        exact h' i (by lia)
    rw [← add_assoc, weakRecordCount_succ, ih, weakRecordCount_succ, add_assoc]
    simp only [hiff]

/-- **Restarting at the first weak record.** If `t > 0` is the first positive time at which `S` is
at least `S 0`, the weak records of `S` up to `t + k` are `t` and the weak records up to `k` of the
sequence restarted at `t`. -/
theorem weakRecordCount_add_of_first (ht : 0 < t) (hlt : ∀ j, 0 < j → j < t → S j < S 0)
    (hle : S 0 ≤ S t) (k : ℕ) :
    weakRecordCount S (t + k) = weakRecordCount (fun i ↦ S (t + i)) k + 1 := by
  have hbelow (l : ℕ) (hl : l < t) : S l ≤ S t := by
    rcases l.eq_zero_or_pos with rfl | hl0
    exacts [hle, (hlt l hl0 hl).le.trans hle]
  have hone : weakRecordCount S t = 1 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ht.ne'
    rw [weakRecordCount_succ, weakRecordCount_eq_zero fun j hj hjs ↦ hlt j hj (by lia),
      ite_eq_left fun l hl ↦ hbelow l (by lia)]
  rw [weakRecordCount_add hbelow, hone, add_comm]

end Preorder

end TauCeti
