/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Sort
import TauCeti.Data.Finset.Basic

/-!
# Completion times on one machine

A sequence assigns each job a distinct position, starting at zero. The machine processes
the jobs in that order without idle time. Thus `completionTime` sums processing times over
a prefix including the job itself.

The exchange lemmas describe the effect of swapping two adjacent jobs. Deletion uses
`eraseJob` to rank the remaining jobs in their original order. The exact change in each
completion time depends only on whether the removed job preceded it.
-/

public section

open Finset

namespace TauCeti.Scheduling

variable {J T : Type*} [Fintype J] {σ : J ≃ Fin (Fintype.card J)} {i j : J}

section
variable [AddCommMonoid T] (p : J → T)

/-- The time at which job `j` finishes in sequence `σ` with processing times `p`. -/
def completionTime (σ : J ≃ Fin (Fintype.card J)) (j : J) : T :=
  ∑ i with σ i ≤ σ j, p i

/-- The completion time includes the processing time of the job itself. -/
theorem completionTime_def (σ : J ≃ Fin (Fintype.card J)) (j : J) :
    completionTime p σ j = ∑ i with σ i ≤ σ j, p i := (rfl)

/-- The last job finishes at the total processing time. -/
theorem completionTime_eq_sum_of_last (hj : ∀ k, σ k ≤ σ j) :
    completionTime p σ j = ∑ k, p k := by
  simp [completionTime, hj]

/-- Split the completion time into the work strictly before the job and its own duration. -/
theorem completionTime_eq_sum_lt_add (σ : J ≃ Fin (Fintype.card J)) (j : J) :
    completionTime p σ j = (∑ i with σ i < σ j, p i) + p j := by
  classical
  unfold completionTime
  rw [filter_le_eq_insert_filter_lt σ.injective j, sum_insert (by simp), add_comm]

/-- Consecutive completion times differ by the processing time of the second job. -/
theorem completionTime_of_adjacent (h : (σ j).val = (σ i).val + 1) :
    completionTime p σ j = completionTime p σ i + p j := by
  rw [completionTime_eq_sum_lt_add p σ j, completionTime_def]
  congr 2
  exact filter_congr fun k _ => by simp only [Fin.lt_def, Fin.le_def, h, Nat.lt_add_one_iff]

section
variable [DecidableEq J]

/-- Moving a job to a later job's position by swapping preserves the completion time
at that position, even if the two jobs are not adjacent. -/
theorem completionTime_swap_left (h : σ i ≤ σ j) :
    completionTime p ((Equiv.swap i j).trans σ) i = completionTime p σ j := by
  apply sum_congr _ fun _ _ => rfl
  refine filter_congr fun k _ => ?_
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  exact Iff.of_eq (Equiv.apply_swap_eq_self (v := fun a => σ a ≤ σ j)
    (i := i) (j := j) (propext (by simp [h])) k)

/-- Swapping adjacent jobs leaves every other completion time unchanged. -/
theorem completionTime_swap_of_ne (h : (σ j).val = (σ i).val + 1) {k : J}
    (hi : k ≠ i) (hj : k ≠ j) :
    completionTime p ((Equiv.swap i j).trans σ) k = completionTime p σ k := by
  have hki := Fin.val_ne_iff.mpr (σ.injective.ne hi)
  have he : σ i ≤ σ k ↔ σ j ≤ σ k := by simp only [Fin.le_def]; omega
  apply sum_congr _ fun _ _ => rfl
  refine filter_congr fun a _ => ?_
  simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
  exact Iff.of_eq (Equiv.apply_swap_eq_self (v := fun b => σ b ≤ σ k) (propext he) a)

end
end

/-- Moving a job to an earlier position by swapping replaces the old job's duration
in that prefix, even if the positions are not adjacent. -/
theorem completionTime_swap_right [DecidableEq J] [AddCommGroup T] (p : J → T)
    (h : σ i ≤ σ j) :
    completionTime p ((Equiv.swap i j).trans σ) j = completionTime p σ i - p i + p j := by
  rw [completionTime_eq_sum_lt_add, completionTime_eq_sum_lt_add p σ, add_sub_cancel_right]
  congr 2
  refine filter_congr fun k _ => ?_
  simp only [Equiv.trans_apply, Equiv.swap_apply_right]
  exact Iff.of_eq (Equiv.apply_swap_eq_self (v := fun a => σ a < σ i)
    (i := i) (j := j) (propext (by simp [h.not_gt])) k)

/-- Delete `l` and close the gap by numbering the other jobs in their original order. -/
noncomputable def eraseJob [DecidableEq J] (σ : J ≃ Fin (Fintype.card J)) (l : J) :
    {k // k ≠ l} ≃ Fin (Fintype.card {k // k ≠ l}) :=
  let _ := LinearOrder.lift' (fun k : {k // k ≠ l} => σ k)
    (σ.injective.comp Subtype.val_injective)
  (Fintype.orderIsoFinOfCardEq {k // k ≠ l} rfl).symm.toEquiv

section
variable [DecidableEq J] {l : J}

/-- The relative order of surviving jobs is unchanged by deletion. -/
@[simp]
theorem eraseJob_le_eraseJob_iff (i j : {k // k ≠ l}) :
    eraseJob σ l i ≤ eraseJob σ l j ↔ σ i ≤ σ j := by
  simp only [eraseJob, OrderIso.coe_toEquiv, OrderIso.le_iff_le]
  rfl

/-- Deletion preserves strict precedence between surviving jobs. -/
@[simp]
theorem eraseJob_lt_eraseJob_iff (i j : {k // k ≠ l}) :
    eraseJob σ l i < eraseJob σ l j ↔ σ i < σ j := by
  simp only [lt_iff_not_ge, eraseJob_le_eraseJob_iff]

/-- Deletion removes precisely the processing time of `l` from the completion times
of jobs that followed it, leaving earlier completion times unchanged. -/
theorem completionTime_eq_add_eraseJob [AddCommMonoid T] (p : J → T) (j : {k // k ≠ l}) :
    completionTime p σ j = (if σ l < σ j then p l else 0) +
      completionTime (fun k => p k.val) (eraseJob σ l) j := by
  simp only [completionTime, sum_filter, eraseJob_le_eraseJob_iff]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ l]
  simp only [le_iff_lt_or_eq (a := σ l), σ.injective.ne j.property.symm, or_false]

end

section
variable [AddCommMonoid T] [Preorder T] [AddLeftMono T] {p : J → T}

/-- With nonnegative processing times, later jobs finish no earlier. -/
theorem completionTime_le (hp : ∀ k, 0 ≤ p k) (h : σ i ≤ σ j) :
    completionTime p σ i ≤ completionTime p σ j :=
  sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ fun _ _ hk => hk.trans h) fun k _ _ => hp k

/-- Removing a job of nonnegative duration never delays a surviving job. -/
theorem completionTime_eraseJob_le [DecidableEq J] {l : J} (hl : 0 ≤ p l)
    (j : {k // k ≠ l}) :
    completionTime (fun k => p k.val) (eraseJob σ l) j ≤ completionTime p σ j := by
  rw [completionTime_eq_add_eraseJob p j]
  exact le_add_of_nonneg_left (by split <;> simp [hl])

end

end TauCeti.Scheduling
