/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Completion times on one machine

A sequence assigns each job a distinct position, starting at zero. The machine processes
the jobs in that order without idle time. Thus `completionTime` sums processing times over
a prefix including the job itself.

The exchange lemmas describe the effect of swapping two adjacent jobs. Deletion uses
`eraseJob` to rank the remaining jobs in their original order. The exact change in each
completion time depends only on whether the removed job preceded it.
-/

@[expose] public section

open Finset

namespace TauCeti.Scheduling

variable {J T : Type*} [Fintype J] {σ : J ≃ Fin (Fintype.card J)} {i j : J}

section
variable [AddCommMonoid T] (p : J → T)

/-- The time at which job `j` finishes in sequence `σ` with processing times `p`. -/
def completionTime (σ : J ≃ Fin (Fintype.card J)) (j : J) : T :=
  ∑ i with σ i ≤ σ j, p i

/-- The last job finishes at the total processing time. -/
theorem completionTime_eq_sum_of_last (hj : ∀ k, σ k ≤ σ j) :
    completionTime p σ j = ∑ k, p k := by
  simp [completionTime, hj]

/-- Consecutive completion times differ by the processing time of the second job. -/
theorem completionTime_of_adjacent (h : (σ j).val = (σ i).val + 1) :
    completionTime p σ j = completionTime p σ i + p j := by
  classical
  have he : (univ.filter fun k => σ k ≤ σ j).erase j = univ.filter fun k => σ k ≤ σ i := by
    ext k
    simp only [mem_erase, mem_filter, mem_univ, true_and, ← σ.injective.ne_iff,
      ← Fin.val_ne_iff, Fin.le_def]
    omega
  unfold completionTime
  rw [← he, sum_erase_add _ _ (by simp)]

section
variable [DecidableEq J]

/-- Moving a job to a later job's position by swapping preserves the completion time
at that position, even if the two jobs are not adjacent. -/
theorem completionTime_swap_left (h : σ i ≤ σ j) :
    completionTime p ((Equiv.swap i j).trans σ) i = completionTime p σ j := by
  apply sum_congr _ fun _ _ => rfl
  ext k
  by_cases hi : k = i
  · simp [hi, h]
  by_cases hj : k = j
  · simp [hj, h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Swapping adjacent jobs leaves every other completion time unchanged. -/
theorem completionTime_swap_of_ne (h : (σ j).val = (σ i).val + 1) {k : J}
    (hi : k ≠ i) (hj : k ≠ j) :
    completionTime p ((Equiv.swap i j).trans σ) k = completionTime p σ k := by
  have hki := Fin.val_ne_iff.mpr (σ.injective.ne hi)
  have he : σ i ≤ σ k ↔ σ j ≤ σ k := by simp only [Fin.le_def]; omega
  apply sum_congr _ fun _ _ => rfl
  ext a
  simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
  by_cases hai : a = i
  · simp [hai, he]
  by_cases haj : a = j
  · simp [haj, he]
  rw [Equiv.swap_apply_of_ne_of_ne hai haj]

end
end

/-- After an adjacent exchange the second job takes the first job's place,
replacing its contribution to the prefix sum. -/
theorem completionTime_swap_right [DecidableEq J] [AddCommGroup T] (p : J → T)
    (h : (σ j).val = (σ i).val + 1) :
    completionTime p ((Equiv.swap i j).trans σ) j = completionTime p σ i - p i + p j := by
  have h' : (((Equiv.swap i j).trans σ) i).val =
      (((Equiv.swap i j).trans σ) j).val + 1 := by simpa using h
  rw [eq_sub_iff_add_eq.mpr (completionTime_of_adjacent p h').symm,
    completionTime_swap_left p (show σ i ≤ σ j by omega), completionTime_of_adjacent p h,
    sub_add_eq_add_sub]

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
