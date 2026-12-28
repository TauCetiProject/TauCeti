/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.PartialSups
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Data.Nat.RevPrefix
public import TauCeti.Order.WeakRecord
import Mathlib.Algebra.Order.Group.PartialSups
import TauCeti.Order.PartialSups
import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Weak records of the walk of a plane forest

Let `S = TauCeti.forestWalk x` be the walk of an offspring sequence `x`, with steps `x i - 1`.
Reversing the first `k` offspring numbers turns the two quantities attached to the vertex `k`,

* its height `TauCeti.forestHeight x k`, a number of backward weak records of `S`,
* the height of `S` above its running minimum `TauCeti.forestWalkInf x k`,

into the number of weak records of the reversed walk up to time `k` and its running maximum at
time `k`. These two are read off the successive weak records: with `TauCeti.forestLadderTime x` the
time of the first weak record and `TauCeti.forestLadderShift x` the offspring sequence from that
time on, the running maximum at time `k` is the sum of the heights of the weak records up to `k`,
the `i`-th one being the height of the first weak record of the `i`-times shifted sequence.

This is the deterministic part of the comparison between the height process and the Łukasiewicz
path of a critical Bienaymé–Galton–Watson forest.

## Main declarations

* `TauCeti.forestWalkInf`: the running minimum of the walk, and
  `TauCeti.forestWalkInf_eq_neg_partialSups`: it is minus the running maximum of the opposite walk.
* `TauCeti.forestLadderTime`, `TauCeti.forestLadderShift`: the first weak record time and the
  offspring sequence after it.
* `TauCeti.forestHeight_eq_weakRecordCount`, `TauCeti.forestWalk_sub_forestWalkInf`: the height
  and the height above the running minimum, in terms of the reversed walk.
* `TauCeti.partialSups_forestWalk_eq_sum`: the running maximum is the sum of the heights of the
  weak records.
* `TauCeti.tendsto_weakRecordCount_forestWalk`: the number of weak records tends to infinity if
  there is always another one.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Section 1.2,
  Lemma 1.9 and the proof of Theorem 1.8, pp. 255–257.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), Section 2.2.
-/

public section

open Finset Filter

namespace TauCeti

variable {x : ℕ → ℕ} {k : ℕ}

/-! ### The running minimum and the reversed walk -/

/-- The running minimum `min_{j ≤ k} S_j` of the walk `S` of an offspring sequence. -/
def forestWalkInf (x : ℕ → ℕ) (k : ℕ) : ℤ :=
  (range (k + 1)).inf' nonempty_range_add_one (forestWalk x)

theorem forestWalkInf_def (x : ℕ → ℕ) (k : ℕ) :
    forestWalkInf x k = (range (k + 1)).inf' nonempty_range_add_one (forestWalk x) := (rfl)

@[simp] theorem le_forestWalkInf_iff {a : ℤ} :
    a ≤ forestWalkInf x k ↔ ∀ j ≤ k, a ≤ forestWalk x j := by
  simp [forestWalkInf_def]

theorem forestWalkInf_le (x : ℕ → ℕ) {j : ℕ} (hj : j ≤ k) : forestWalkInf x k ≤ forestWalk x j :=
  le_forestWalkInf_iff.1 le_rfl j hj

/-- The running minimum of the walk, read in an ordered ring `R`. -/
theorem intCast_forestWalkInf {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (x : ℕ → ℕ) (k : ℕ) : (forestWalkInf x k : R) =
      (range (k + 1)).inf' nonempty_range_add_one fun j ↦ (forestWalk x j : R) := by
  rw [forestWalkInf_def]
  exact apply_inf'_eq_inf'_comp _ (Int.cast : ℤ → R) fun _ _ ↦ Int.cast_mono.map_min

@[simp] theorem forestWalkInf_zero (x : ℕ → ℕ) : forestWalkInf x 0 = 0 := by
  simp [forestWalkInf_def]

theorem forestWalkInf_succ (x : ℕ → ℕ) (k : ℕ) :
    forestWalkInf x (k + 1) = min (forestWalkInf x k) (forestWalk x (k + 1)) :=
  eq_of_forall_le_iff fun a ↦ by simp [Nat.le_succ_iff, or_imp, forall_and]

/-- The running minimum of the walk is minus the running maximum of the opposite of the walk. -/
theorem forestWalkInf_eq_neg_partialSups (x : ℕ → ℕ) (k : ℕ) :
    forestWalkInf x k = -partialSups (fun j ↦ -forestWalk x j) k :=
  eq_of_forall_le_iff fun a ↦ by simp [le_neg (a := a)]

/-- If the walk at time `m` is at most its earlier values, its running minimum from time `m` on is
that of the walk of the offspring sequence starting at `m`, shifted by the value at `m`. -/
theorem forestWalkInf_add_of_forall_le {m : ℕ} (h : ∀ j < m, forestWalk x m ≤ forestWalk x j)
    (k : ℕ) :
    forestWalkInf x (m + k) = forestWalk x m + forestWalkInf (fun j ↦ x (m + j)) k := by
  refine eq_of_forall_le_iff fun a ↦ ?_
  rw [← sub_le_iff_le_add', le_forestWalkInf_iff, le_forestWalkInf_iff]
  simp only [sub_le_iff_le_add', ← forestWalk_add]
  have hdual := partialSups_add_of_forall_lt_le (S := fun j ↦ OrderDual.toDual (forestWalk x j)) h k
  simpa [partialSups_le_iff] using congrArg (· ≤ OrderDual.toDual a) hdual

/-- The walk of the sequence with its first `k` entries reversed is the walk read backwards from
time `k`. -/
theorem forestWalk_reversePrefix (x : ℕ → ℕ) {j : ℕ} (hj : j ≤ k) :
    forestWalk (k.reversePrefix x) j = forestWalk x k - forestWalk x (k - j) := by
  have h := Probability.partialSum_reflect (fun i (u : ℕ → ℕ) ↦ (u i : ℤ) - 1) hj x
  simp only [Probability.partialSum_apply] at h
  rw [forestWalk_eq_sum, forestWalk_eq_sum, forestWalk_eq_sum, ← h]
  exact sum_congr rfl fun i hi ↦ by
    rw [Nat.reversePrefix_apply_of_lt ((mem_range.1 hi).trans_le hj)]

/-- The height of the vertex `k` is the number of weak records up to time `k` of the walk with its
first `k` steps reversed. -/
theorem forestHeight_eq_weakRecordCount (x : ℕ → ℕ) (k : ℕ) :
    forestHeight x k = weakRecordCount (forestWalk (k.reversePrefix x)) k := by
  rw [forestHeight_def, weakRecordCount_def]
  refine card_bij' (fun j _ ↦ k - j) (fun j _ ↦ k - j) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · simp only [mem_filter, mem_range, mem_Icc] at hj ⊢
    refine ⟨by lia, fun l hl ↦ ?_⟩
    rw [forestWalk_reversePrefix x (by lia), forestWalk_reversePrefix x (by lia),
      Nat.sub_sub_self hj.1.le]
    exact sub_le_sub_left (hj.2 (k - l) (by lia)) _
  · simp only [mem_filter, mem_range, mem_Icc] at hj ⊢
    refine ⟨by lia, fun l hl ↦ ?_⟩
    rcases hl.1.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h := hj.2 (k - l) (by lia)
    rw [forestWalk_reversePrefix x (by lia), forestWalk_reversePrefix x (by lia),
      Nat.sub_sub_self hl.2] at h
    lia
  · simp only [mem_filter, mem_range] at hj
    lia
  · simp only [mem_filter, mem_Icc] at hj
    lia

/-- The walk at time `k` is above its running minimum by the running maximum at time `k` of the
walk with its first `k` steps reversed. -/
theorem forestWalk_sub_forestWalkInf (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x k - forestWalkInf x k = partialSups (forestWalk (k.reversePrefix x)) k := by
  refine eq_of_forall_ge_iff fun a ↦ ?_
  rw [sub_le_comm, le_forestWalkInf_iff, partialSups_le_iff]
  constructor <;> intro h j hj
  · rw [forestWalk_reversePrefix x hj]
    linarith [h (k - j) (Nat.sub_le k j)]
  · have := h (k - j) (Nat.sub_le k j)
    rw [forestWalk_reversePrefix x (Nat.sub_le k j), Nat.sub_sub_self hj] at this
    linarith

/-! ### The first weak record -/

/-- The first positive time at which the walk of `x` is nonnegative, that is, its first weak record
time; it is `0` if the walk is negative at all positive times. -/
noncomputable def forestLadderTime (x : ℕ → ℕ) : ℕ :=
  (Function.hittingAfter (forestWalk x) (Set.Ici 0) 1).untopD 0

theorem forestLadderTime_def (x : ℕ → ℕ) :
    forestLadderTime x = (Function.hittingAfter (forestWalk x) (Set.Ici 0) 1).untopD 0 := (rfl)

/-- The walk has its first weak record at the positive time `n` exactly when it is nonnegative at
`n` and negative at the positive times before `n`. -/
theorem forestLadderTime_eq_iff {n : ℕ} (hn : 0 < n) :
    forestLadderTime x = n ↔ 0 ≤ forestWalk x n ∧ ∀ j, 0 < j → j < n → forestWalk x j < 0 := by
  rw [forestLadderTime_def, WithTop.untopD_eq_iff, or_iff_left fun h ↦ hn.ne h.2.symm,
    Function.hittingAfter_eq_iff]
  simp only [Set.mem_Ici, Set.mem_Ico, not_le, and_imp, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  exact and_iff_right hn.ne'

/-- There is no weak record exactly when the walk is negative at all positive times. -/
@[simp] theorem forestLadderTime_eq_zero_iff :
    forestLadderTime x = 0 ↔ ∀ n, 0 < n → forestWalk x n < 0 := by
  have hne : Function.hittingAfter (forestWalk x) (Set.Ici 0) 1 ≠ .some 0 := fun h ↦
    Nat.not_succ_le_zero 0 (Function.hittingAfter_eq_iff.1 h).1
  rw [forestLadderTime_def, WithTop.untopD_eq_iff, or_iff_right hne,
    and_iff_left rfl, Function.hittingAfter_eq_top_iff]
  simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- The walk is nonnegative at its first weak record time; at the default value `0` it is `0`. -/
theorem forestWalk_forestLadderTime_nonneg (x : ℕ → ℕ) :
    0 ≤ forestWalk x (forestLadderTime x) := by
  rcases (forestLadderTime x).eq_zero_or_pos with h | h
  · simp [h]
  · exact ((forestLadderTime_eq_iff h).1 rfl).1

theorem forestWalk_neg_of_lt_forestLadderTime {j : ℕ} (hj : 0 < j) (h : j < forestLadderTime x) :
    forestWalk x j < 0 :=
  ((forestLadderTime_eq_iff (hj.trans h)).1 rfl).2 j hj h

/-- The offspring sequence from the first weak record time of its walk on; it is `x` itself if
there is no weak record. -/
noncomputable def forestLadderShift (x : ℕ → ℕ) : ℕ → ℕ :=
  fun i ↦ x (forestLadderTime x + i)

theorem forestLadderShift_def (x : ℕ → ℕ) :
    forestLadderShift x = fun i ↦ x (forestLadderTime x + i) := (rfl)

theorem forestLadderShift_apply (x : ℕ → ℕ) (i : ℕ) :
    forestLadderShift x i = x (forestLadderTime x + i) := (rfl)

/-- The walk after its first weak record. -/
theorem forestWalk_forestLadderTime_add (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x (forestLadderTime x + k) =
      forestWalk x (forestLadderTime x) + forestWalk (forestLadderShift x) k := by
  rw [forestWalk_add, forestLadderShift_def]

/-- The walk has no weak record up to time `k` exactly when its first weak record, if any, is after
time `k`. -/
theorem weakRecordCount_forestWalk_eq_zero_iff :
    weakRecordCount (forestWalk x) k = 0 ↔ forestLadderTime x = 0 ∨ k < forestLadderTime x := by
  rw [weakRecordCount_eq_zero_iff, forestWalk_zero]
  constructor
  · intro h
    by_contra! hle
    exact (h _ (Nat.pos_of_ne_zero hle.1) hle.2).not_ge (forestWalk_forestLadderTime_nonneg x)
  · rintro (h | h) j hj hjk
    · exact forestLadderTime_eq_zero_iff.1 h j hj
    · exact forestWalk_neg_of_lt_forestLadderTime hj (hjk.trans_lt h)

/-- The weak records of the walk are the first one and those of the walk after it. -/
theorem weakRecordCount_forestWalk_forestLadderTime_add (h : forestLadderTime x ≠ 0) (k : ℕ) :
    weakRecordCount (forestWalk x) (forestLadderTime x + k) =
      weakRecordCount (forestWalk (forestLadderShift x)) k + 1 := by
  rw [weakRecordCount_add_of_first (Nat.pos_of_ne_zero h)
    (fun j hj hlt ↦ by simpa using forestWalk_neg_of_lt_forestLadderTime hj hlt)
    (by simpa using forestWalk_forestLadderTime_nonneg x)]
  simp only [forestWalk_forestLadderTime_add]
  simpa using (OrderEmbedding.addLeft (forestWalk x (forestLadderTime x))).weakRecordCount_comp
    (forestWalk (forestLadderShift x)) k

theorem partialSups_forestWalk_nonneg (x : ℕ → ℕ) (k : ℕ) : 0 ≤ partialSups (forestWalk x) k := by
  simpa using le_partialSups_of_le (forestWalk x) k.zero_le

/-- The running maximum of the walk is `0` as long as there is no weak record. -/
theorem partialSups_forestWalk_eq_zero (h : weakRecordCount (forestWalk x) k = 0) :
    partialSups (forestWalk x) k = 0 := by
  refine le_antisymm (partialSups_le _ _ _ fun j hj ↦ ?_) (partialSups_forestWalk_nonneg x k)
  rcases j.eq_zero_or_pos with rfl | hj0
  · simp
  · simpa using (weakRecordCount_eq_zero_iff.1 h j hj0 hj).le

/-- The running maximum of the walk from its first weak record on. If there is no weak record,
both sides are the running maximum of the walk itself. -/
theorem partialSups_forestWalk_forestLadderTime_add (x : ℕ → ℕ) (k : ℕ) :
    partialSups (forestWalk x) (forestLadderTime x + k) =
      forestWalk x (forestLadderTime x) + partialSups (forestWalk (forestLadderShift x)) k := by
  rw [partialSups_add_of_forall_lt_le fun j hj ↦ ?_]
  · simp only [forestWalk_forestLadderTime_add]
    exact partialSups_const_add _ _ _
  · refine le_trans ?_ (forestWalk_forestLadderTime_nonneg x)
    rcases j.eq_zero_or_pos with rfl | hj0
    · simp
    · exact (forestWalk_neg_of_lt_forestLadderTime hj0 hj).le

/-! ### Successive weak records -/

/-- **The running maximum is the sum of the ladder heights.** The running maximum of the walk at
time `k` is the sum, over the weak records up to time `k`, of their heights above the preceding one
(above `0` for the first). -/
theorem partialSups_forestWalk_eq_sum (x : ℕ → ℕ) (k : ℕ) :
    partialSups (forestWalk x) k = ∑ i ∈ range (weakRecordCount (forestWalk x) k),
      forestWalk (forestLadderShift^[i] x) (forestLadderTime (forestLadderShift^[i] x)) := by
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases h : weakRecordCount (forestWalk x) k = 0
    · simp [h, partialSups_forestWalk_eq_zero h]
    · rw [weakRecordCount_forestWalk_eq_zero_iff, not_or, not_lt] at h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.2
      rw [partialSups_forestWalk_forestLadderTime_add,
        weakRecordCount_forestWalk_forestLadderTime_add h.1, sum_range_succ',
        ih m (by lia) (forestLadderShift x), add_comm]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

/-- If the walk has another weak record after each of its weak records, the number of its weak
records tends to infinity. -/
theorem tendsto_weakRecordCount_forestWalk
    (h : ∀ i, forestLadderTime (forestLadderShift^[i] x) ≠ 0) :
    Tendsto (weakRecordCount (forestWalk x)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (weakRecordCount_mono _) fun b ↦ ?_
  induction b generalizing x with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    have h0 : forestLadderTime x ≠ 0 := h 0
    obtain ⟨m, hm⟩ := ih (x := forestLadderShift x) fun i ↦ by
      simpa only [Function.iterate_succ_apply] using h (i + 1)
    refine ⟨forestLadderTime x + m, ?_⟩
    rw [weakRecordCount_forestWalk_forestLadderTime_add h0]
    exact Nat.succ_le_succ hm

end TauCeti
