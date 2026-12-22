/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# List schedules and Graham's bound

Jobs `j` with processing times `p j` are assigned to finitely many identical machines by a map
`σ` from jobs to machines. The load of a machine is the total processing time of the jobs on it,
and the makespan of `σ` is the largest load. The jobs are listed in a linear order, and `σ` is a
list schedule when every job is placed on a machine that is least loaded by the earlier jobs.
Every way of breaking ties is a list schedule, so a statement about all list schedules covers
every run of Graham's list scheduling method.

The main results are Graham's two bounds. For nonnegative processing times on `m` machines,
every list schedule has makespan at most `2 - 1 / m` times the makespan of every assignment, and
at most `4 / 3 - 1 / (3 * m)` times when the processing times are nonincreasing. Both bounds are
attained. For `m * (m - 1)` jobs of processing time `1` followed by one job of processing time
`m`, every list schedule has makespan `2 * m - 1` and some assignment has makespan `m`. For two
jobs of each processing time `2 * m - 1, …, m + 1` followed by three jobs of processing time `m`,
every list schedule has makespan `4 * m - 1` and some assignment has makespan `3 * m`.

## Main definitions

* `TauCeti.load p σ i`: the sum of `p j` over the jobs `j` with `σ j = i`.
* `TauCeti.makespan p σ`: the largest load of a machine.
* `TauCeti.maxLoad L`: the largest entry of a load vector `L : ι → ℕ`, `0` when `ι` is empty.
* `TauCeti.IsListSchedule p σ`: each job `j` lies on a machine whose load from the jobs before
  `j` is least.
* `TauCeti.grahamTightTimes m`: `m * (m - 1)` jobs of processing time `1` followed by one job of
  processing time `m`.
* `TauCeti.grahamAntitoneTightTimes m`: two jobs of each processing time
  `2 * m - 1, …, m + 1` followed by three jobs of processing time `m`.

## Main statements

* `TauCeti.sum_div_card_le_makespan`, `TauCeti.le_makespan`: the makespan of every assignment
  is at least the average load and, for nonnegative processing times, at least every
  processing time.
* `TauCeti.exists_isListSchedule`: list schedules exist.
* `TauCeti.IsListSchedule.comp`, `TauCeti.IsListSchedule.comp_castLE`: an initial segment of a
  list schedule is a list schedule of the initial segment of the jobs.
* `TauCeti.IsListSchedule.exists_makespan_le`: the makespan of a list schedule is at most the
  average load plus `1 - 1 / m` times the processing time of some job.
* `TauCeti.IsListSchedule.makespan_le`: Graham's bound `2 - 1 / m`.
* `TauCeti.IsListSchedule.makespan_grahamTightTimes`,
  `TauCeti.exists_makespan_grahamTightTimes_eq`: the bound is attained.
* `TauCeti.IsListSchedule.makespan_le_of_forall_lt_three_mul`: for nonnegative and
  nonincreasing processing times, a list schedule is no worse than every assignment whose
  makespan is less than three times every processing time.
* `TauCeti.IsListSchedule.makespan_le_of_antitone`: Graham's bound `4 / 3 - 1 / (3 * m)` for
  nonincreasing processing times.
* `TauCeti.IsListSchedule.makespan_grahamAntitoneTightTimes`,
  `TauCeti.exists_makespan_grahamAntitoneTightTimes_eq`: the bound is attained.

## References

* R. L. Graham, *Bounds for certain multiprocessing anomalies*, Bell System Tech. J. 45 (1966),
  1563-1581.
* R. L. Graham, *Bounds on multiprocessing timing anomalies*, SIAM J. Appl. Math. 17 (1969),
  416-429.
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 2.3 (Theorem 2.7 and Lemma 2.8 for nonincreasing processing
  times).
-/

public section

open Finset

namespace TauCeti

variable {ι ι' κ R : Type*}

section Load

variable [Fintype ι] [DecidableEq κ] [AddCommMonoid R]

/-- The load of machine `i` under the assignment `σ` of jobs with processing times `p`: the sum
of `p j` over the jobs `j` that `σ` places on `i`. -/
def load (p : ι → R) (σ : ι → κ) (i : κ) : R :=
  ∑ j with σ j = i, p j

theorem load_def (p : ι → R) (σ : ι → κ) (i : κ) : load p σ i = ∑ j with σ j = i, p j :=
  (rfl)

/-- The loads of the machines add up to the total processing time. -/
@[simp]
theorem sum_load [Fintype κ] (p : ι → R) (σ : ι → κ) : ∑ i, load p σ i = ∑ j, p j :=
  sum_fiberwise univ σ p

/-- Without jobs every machine has load `0`. -/
@[simp]
theorem load_of_isEmpty [IsEmpty ι] (p : ι → R) (σ : ι → κ) (i : κ) : load p σ i = 0 := by
  simp [load_def]

variable [PartialOrder R] [IsOrderedAddMonoid R] {p : ι → R}

theorem load_nonneg (hp : ∀ j, 0 ≤ p j) (σ : ι → κ) (i : κ) : 0 ≤ load p σ i :=
  sum_nonneg fun j _ ↦ hp j

/-- For nonnegative processing times, the machine of a job has load at least the processing
time of that job. -/
theorem le_load (hp : ∀ j, 0 ≤ p j) (σ : ι → κ) (j : ι) : p j ≤ load p σ (σ j) :=
  single_le_sum (fun k _ ↦ hp k) (by simp)

end Load

/-- With processing time `1` for every job, the load of a machine is its number of jobs. -/
@[simp]
theorem load_one_apply [Fintype ι] [DecidableEq κ] [AddCommMonoidWithOne R] (σ : ι → κ)
    (i : κ) :
    load (1 : ι → R) σ i = #{j | σ j = i} := by
  simp [load_def]

section MaxLoad

variable [Fintype ι]

/-- The largest entry of a load vector `L`. It is `0` when there are no bins. -/
def maxLoad (L : ι → ℕ) : ℕ :=
  univ.sup L

-- The parentheses in `(rfl)` opt out of the exported-theorem exposure check.
/-- The defining formula of `maxLoad`. -/
theorem maxLoad_def (L : ι → ℕ) : maxLoad L = univ.sup L :=
  (rfl)

/-- With no bins, the largest load is `0`. -/
@[simp]
theorem maxLoad_of_isEmpty [IsEmpty ι] (L : ι → ℕ) : maxLoad L = 0 := by
  simp [maxLoad_def]

/-- The largest load is at most `k` if and only if every load is at most `k`. -/
@[simp]
theorem maxLoad_le_iff {L : ι → ℕ} {k : ℕ} : maxLoad L ≤ k ↔ ∀ j, L j ≤ k := by
  simp [maxLoad_def]

/-- Every load is at most the largest load. -/
theorem le_maxLoad (L : ι → ℕ) (j : ι) : L j ≤ maxLoad L :=
  Finset.le_sup (mem_univ j)

/-- The largest load is more than `k` if and only if some load is more than `k`. -/
theorem lt_maxLoad_iff {L : ι → ℕ} {k : ℕ} : k < maxLoad L ↔ ∃ j, k < L j := by
  simp [maxLoad_def, Finset.lt_sup_iff]

/-- With at least one bin, some bin has the largest load. -/
theorem exists_eq_maxLoad [Nonempty ι] (L : ι → ℕ) : ∃ j, L j = maxLoad L := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup univ univ_nonempty L
  exact ⟨j, hj.symm⟩

end MaxLoad

section Makespan

variable [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ] [AddCommMonoid R] [LinearOrder R]

/-- The makespan of the assignment `σ`: the largest load of a machine. -/
def makespan (p : ι → R) (σ : ι → κ) : R :=
  univ.sup' univ_nonempty (load p σ)

theorem makespan_def (p : ι → R) (σ : ι → κ) :
    makespan p σ = univ.sup' univ_nonempty (load p σ) :=
  (rfl)

theorem load_le_makespan (p : ι → R) (σ : ι → κ) (i : κ) : load p σ i ≤ makespan p σ :=
  le_sup' (load p σ) (mem_univ i)

theorem makespan_le_iff {p : ι → R} {σ : ι → κ} {a : R} :
    makespan p σ ≤ a ↔ ∀ i, load p σ i ≤ a := by
  simp [makespan_def]

/-- Some machine has load equal to the makespan. -/
theorem exists_load_eq_makespan (p : ι → R) (σ : ι → κ) : ∃ i, load p σ i = makespan p σ :=
  let ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty (load p σ)
  ⟨i, h.symm⟩

/-- Without jobs the makespan is `0`. -/
@[simp]
theorem makespan_of_isEmpty [IsEmpty ι] (p : ι → R) (σ : ι → κ) : makespan p σ = 0 := by
  obtain ⟨i, hi⟩ := exists_load_eq_makespan p σ
  rw [← hi, load_of_isEmpty]

variable [IsOrderedAddMonoid R] {p : ι → R}

/-- The total processing time is at most the number of machines times the makespan. -/
theorem sum_le_card_nsmul_makespan (p : ι → R) (σ : ι → κ) :
    ∑ j, p j ≤ Fintype.card κ • makespan p σ := by
  rw [← sum_load p σ]
  exact sum_le_card_nsmul _ _ _ fun i _ ↦ load_le_makespan p σ i

theorem makespan_nonneg (hp : ∀ j, 0 ≤ p j) (σ : ι → κ) : 0 ≤ makespan p σ :=
  (load_nonneg hp σ (Classical.arbitrary κ)).trans (load_le_makespan p σ _)

/-- For nonnegative processing times, the makespan of every assignment is at least every
processing time. -/
theorem le_makespan (hp : ∀ j, 0 ≤ p j) (σ : ι → κ) (j : ι) : p j ≤ makespan p σ :=
  (le_load hp σ j).trans (load_le_makespan p σ _)

end Makespan

/-- The makespan of every assignment is at least the total processing time divided by the
number of machines. -/
theorem sum_div_card_le_makespan [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] (p : ι → R) (σ : ι → κ) :
    (∑ j, p j) / Fintype.card κ ≤ makespan p σ := by
  rw [div_le_iff₀' (by exact_mod_cast Fintype.card_pos), ← nsmul_eq_mul]
  exact sum_le_card_nsmul_makespan p σ

section ListSchedule

variable [LinearOrder ι] [Fintype ι] [DecidableEq κ] [AddCommMonoid R]

/-- The assignment `σ` of the jobs, listed in the order of `ι`, is a list schedule for the
processing times `p` when each job `j` is placed on a machine that is least loaded by the jobs
before `j`: for every machine `i`, the jobs before `j` on the machine `σ j` take at most as long
as the jobs before `j` on `i`. -/
def IsListSchedule [LE R] (p : ι → R) (σ : ι → κ) : Prop :=
  ∀ j i, ∑ k with k < j ∧ σ k = σ j, p k ≤ ∑ k with k < j ∧ σ k = i, p k

theorem isListSchedule_iff [LE R] {p : ι → R} {σ : ι → κ} :
    IsListSchedule p σ ↔
      ∀ j i, ∑ k with k < j ∧ σ k = σ j, p k ≤ ∑ k with k < j ∧ σ k = i, p k :=
  Iff.rfl

/-- The load of a machine from the jobs before `j` depends only on where the jobs before `j`
are placed. -/
private theorem sum_lt_congr {p : ι → R} {σ σ' : ι → κ} {j : ι} (h : ∀ k < j, σ k = σ' k)
    (i : κ) : ∑ k with k < j ∧ σ k = i, p k = ∑ k with k < j ∧ σ' k = i, p k :=
  sum_congr (filter_congr fun k _ ↦ and_congr_right fun hk ↦ by rw [h k hk]) fun _ _ ↦ rfl

/-- Every list of jobs has a list schedule on a nonempty set of machines: place each job in
turn on a machine that is least loaded by the earlier jobs. -/
theorem exists_isListSchedule [Nonempty κ] [LinearOrder R] (p : ι → R) :
    ∃ σ : ι → κ, IsListSchedule p σ := by
  suffices h : ∀ s : Finset ι, ∃ σ : ι → κ, ∀ j ∈ s, ∀ i,
      ∑ k with k < j ∧ σ k = σ j, p k ≤ ∑ k with k < j ∧ σ k = i, p k by
    obtain ⟨σ, hσ⟩ := h univ
    exact ⟨σ, fun j ↦ hσ j (mem_univ j)⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary κ, by simp⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih
    -- the loads before `a` take finitely many values, so some machine is least loaded
    set f : κ → R := fun i ↦ ∑ k with k < a ∧ σ k = i, p k
    have hfin : (Set.range f).Finite :=
      ((univ : Finset ι).powerset.image fun t ↦ ∑ k ∈ t, p k).finite_toSet.subset <| by
        rintro _ ⟨i, rfl⟩
        simp [f]
    obtain ⟨_, ⟨i₀, rfl⟩, hi₀⟩ := Set.exists_min_image _ id hfin (Set.range_nonempty f)
    have key : ∀ j ≤ a, ∀ i, ∑ k with k < j ∧ Function.update σ a i₀ k = i, p k =
        ∑ k with k < j ∧ σ k = i, p k := fun j hj ↦
      sum_lt_congr fun k hk ↦ Function.update_of_ne (hk.trans_le hj).ne _ _
    refine ⟨Function.update σ a i₀, fun j hj i ↦ ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · rw [key j le_rfl, key j le_rfl, Function.update_self]
      exact hi₀ _ ⟨i, rfl⟩
    · have hja := ha j hj
      rw [key j hja.le, key j hja.le, Function.update_of_ne hja.ne]
      exact hσ j hj i

/-- Restricting a list schedule along an order embedding onto a lower set of the jobs gives a
list schedule of the restricted processing times: an initial segment of a list schedule is a
list schedule. -/
theorem IsListSchedule.comp [LE R] [LinearOrder ι'] [Fintype ι'] {p : ι → R} {σ : ι → κ}
    (hσ : IsListSchedule p σ) (e : ι' ↪o ι) (he : IsLowerSet (Set.range e)) :
    IsListSchedule (p ∘ e) (σ ∘ e) := by
  have key : ∀ j' i, ∑ k' with k' < j' ∧ (σ ∘ e) k' = i, (p ∘ e) k' =
      ∑ k with k < e j' ∧ σ k = i, p k := by
    intro j' i
    refine sum_nbij e (fun k' hk' ↦ ?_) e.injective.injOn (fun k hk ↦ ?_) fun _ _ ↦ rfl
    · simp only [Function.comp_apply, mem_filter, mem_univ, true_and] at hk' ⊢
      exact ⟨e.lt_iff_lt.2 hk'.1, hk'.2⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hk
      obtain ⟨k', rfl⟩ := he hk.1.le ⟨j', rfl⟩
      exact ⟨k', by simpa using hk, rfl⟩
  intro j' i
  rw [key, key]
  exact hσ (e j') i

/-- The first `n'` jobs of a list schedule of `n` jobs form a list schedule. -/
theorem IsListSchedule.comp_castLE [LE R] {n n' : ℕ} {p : Fin n → R} {σ : Fin n → κ}
    (hσ : IsListSchedule p σ) (h : n' ≤ n) :
    IsListSchedule (p ∘ Fin.castLE h) (σ ∘ Fin.castLE h) := by
  refine hσ.comp (Fin.castLEOrderEmb h) fun a b hba ha ↦ ?_
  obtain ⟨a', rfl⟩ := ha
  exact ⟨⟨b, (Fin.le_iff_val_le_val.1 hba).trans_lt a'.isLt⟩, Fin.ext (by simp)⟩

/-- If `j` is the last job on its machine, the load of that machine is the load from the jobs
before `j` plus the processing time of `j`. -/
theorem load_eq_sum_add {p : ι → R} {σ : ι → κ} {j : ι}
    (hj : ∀ k, σ k = σ j → k ≤ j) :
    load p σ (σ j) = ∑ k with k < j ∧ σ k = σ j, p k + p j := by
  have : univ.filter (fun k ↦ σ k = σ j) = insert j (univ.filter fun k ↦ k < j ∧ σ k = σ j) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    refine ⟨fun hk ↦ (hj k hk).lt_or_eq.elim (fun h ↦ Or.inr ⟨h, hk⟩) Or.inl, ?_⟩
    rintro (rfl | ⟨-, hk⟩) <;> trivial
  rw [load_def, this, sum_insert (by simp), add_comm]

variable [PartialOrder R] [IsOrderedAddMonoid R] {p : ι → R} {σ : ι → κ}

/-- In a list schedule on `m` machines, `m` times the load of the machine of `j` from the jobs
before `j` is at most the total processing time of the jobs before `j`. -/
theorem IsListSchedule.card_nsmul_sum_le [Fintype κ] (hσ : IsListSchedule p σ) (j : ι) :
    Fintype.card κ • ∑ k with k < j ∧ σ k = σ j, p k ≤ ∑ k with k < j, p k := by
  calc Fintype.card κ • ∑ k with k < j ∧ σ k = σ j, p k
      = ∑ _i : κ, ∑ k with k < j ∧ σ k = σ j, p k := by simp
    _ ≤ ∑ i : κ, ∑ k with k < j ∧ σ k = i, p k := sum_le_sum fun i _ ↦ hσ j i
    _ = ∑ k with k < j, p k := by
      simpa only [filter_filter] using sum_fiberwise (univ.filter (· < j)) σ p

end ListSchedule

section Graham

variable [LinearOrder ι] [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R] {p : ι → R} {σ : ι → κ}

/-- For nonnegative processing times, the makespan is at most the load of the machine of some
job `j₀` just after `j₀` is placed: take `j₀` the last job on a machine of largest load, or any
job when that machine is idle. -/
private theorem exists_makespan_le_sum_add [Nonempty ι] (hp : ∀ j, 0 ≤ p j) (σ : ι → κ) :
    ∃ j₀, makespan p σ ≤ ∑ k with k < j₀ ∧ σ k = σ j₀, p k + p j₀ := by
  obtain ⟨i, hi⟩ := exists_load_eq_makespan p σ
  rcases (univ.filter fun k ↦ σ k = i).eq_empty_or_nonempty with h | h
  · -- the machine of largest load is idle, so the makespan is `0`
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    refine ⟨j₀, ?_⟩
    rw [← hi, load_def, h, sum_empty]
    exact add_nonneg (sum_nonneg fun k _ ↦ hp k) (hp j₀)
  · -- take `j₀` the last job on the machine of largest load
    set j₀ := (univ.filter fun k ↦ σ k = i).max' h
    have hj₀ : σ j₀ = i := (mem_filter.1 (max'_mem _ h)).2
    refine ⟨j₀, le_of_eq ?_⟩
    rw [← hi, ← hj₀, load_eq_sum_add fun k hk ↦ le_max' _ k (by simp [hk, hj₀])]

/-- In a list schedule with nonnegative processing times on `m` machines, the load of the
machine of `j₀` just after `j₀` is placed is at most the total processing time divided by `m`
plus `1 - 1 / m` times the processing time of `j₀`. -/
private theorem IsListSchedule.sum_add_le (hσ : IsListSchedule p σ) (hp : ∀ j, 0 ≤ p j)
    (j₀ : ι) :
    ∑ k with k < j₀ ∧ σ k = σ j₀, p k + p j₀ ≤
      (∑ j, p j) / Fintype.card κ + (1 - 1 / Fintype.card κ) * p j₀ := by
  have hm : (0 : R) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 := hσ.card_nsmul_sum_le j₀
  rw [nsmul_eq_mul] at h1
  have h2 : ∑ k with k < j₀, p k + p j₀ ≤ ∑ j, p j := by
    rw [← sum_filter_add_sum_filter_not univ (· < j₀)]
    exact add_le_add_right (single_le_sum (fun k _ ↦ hp k) (by simp)) _
  have h3 : ∑ k with k < j₀ ∧ σ k = σ j₀, p k ≤ (∑ j, p j - p j₀) / Fintype.card κ := by
    rw [le_div_iff₀' hm]
    linarith
  calc ∑ k with k < j₀ ∧ σ k = σ j₀, p k + p j₀
      ≤ (∑ j, p j - p j₀) / Fintype.card κ + p j₀ := by linarith
    _ = (∑ j, p j) / Fintype.card κ + (1 - 1 / Fintype.card κ) * p j₀ := by
      field_simp
      ring

/-- For nonnegative processing times, the makespan of a list schedule on `m` machines is at
most the total processing time divided by `m` plus `1 - 1 / m` times the processing time of
some job `j₀`. -/
theorem IsListSchedule.exists_makespan_le [Nonempty ι] (hσ : IsListSchedule p σ)
    (hp : ∀ j, 0 ≤ p j) :
    ∃ j₀, makespan p σ ≤
      (∑ j, p j) / Fintype.card κ + (1 - 1 / Fintype.card κ) * p j₀ :=
  let ⟨j₀, hj₀⟩ := exists_makespan_le_sum_add hp σ
  ⟨j₀, hj₀.trans (hσ.sum_add_le hp j₀)⟩

/-- *Graham's bound*: for nonnegative processing times on `m` machines, every list schedule has
makespan at most `2 - 1 / m` times the makespan of every assignment `τ`. -/
theorem IsListSchedule.makespan_le (hσ : IsListSchedule p σ) (hp : ∀ j, 0 ≤ p j)
    (τ : ι → κ) : makespan p σ ≤ (2 - 1 / Fintype.card κ) * makespan p τ := by
  have hcoef := Nat.one_sub_one_div_cast_nonneg (α := R) (Fintype.card κ)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [makespan_of_isEmpty]
    exact mul_nonneg (by linarith) (makespan_nonneg hp τ)
  obtain ⟨j₀, hj₀⟩ := hσ.exists_makespan_le hp
  calc makespan p σ ≤ (∑ j, p j) / Fintype.card κ + (1 - 1 / Fintype.card κ) * p j₀ := hj₀
    _ ≤ makespan p τ + (1 - 1 / Fintype.card κ) * makespan p τ :=
      add_le_add (sum_div_card_le_makespan p τ)
        (mul_le_mul_of_nonneg_left (le_makespan hp τ j₀) hcoef)
    _ = (2 - 1 / Fintype.card κ) * makespan p τ := by ring

omit [Fintype κ] [Nonempty κ] in
/-- For nonnegative processing times, the jobs up to `j₀` on a machine take at most its load. -/
private theorem sum_filter_le_load (hp : ∀ j, 0 ≤ p j) (τ : ι → κ) (j₀ : ι) (i : κ) :
    ∑ k with k ≤ j₀ ∧ τ k = i, p k ≤ load p τ i :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ h ↦ h.2) fun k _ _ ↦ hp k

omit [LinearOrder ι] [Fintype ι] in
/-- Jobs that take at least `p j₀` each and at most `T < 3 * p j₀` together have total weight at
most `2`, where a job weighs `2` when it does not fit beside `j₀` within `T` and `1` otherwise:
there are at most two such jobs, and two of them both fit beside `j₀`. -/
private theorem sum_weight_le_two {s : Finset ι} {j₀ : ι} {T : R} (hp : ∀ k ∈ s, 0 ≤ p k)
    (hs : ∀ k ∈ s, p j₀ ≤ p k) (hsum : ∑ k ∈ s, p k ≤ T) (hT : T < 3 * p j₀) :
    ∑ k ∈ s, (if T < p k + p j₀ then 2 else 1 : ℕ) ≤ 2 := by
  classical
  have hcard : #s ≤ 2 := by
    by_contra! h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 h
    have : p a + p b + p c ≤ T :=
      calc p a + p b + p c = ∑ k ∈ {a, b, c}, p k := by
            rw [sum_insert (by simp [hab, hac]), sum_pair hbc, add_assoc]
        _ ≤ ∑ k ∈ s, p k :=
            sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, ha, hb, hc])
              fun k hk _ ↦ hp k hk
        _ ≤ T := hsum
    linarith [hs a ha, hs b hb, hs c hc]
  rcases Nat.lt_or_ge #s 2 with h | h
  · calc ∑ k ∈ s, (if T < p k + p j₀ then 2 else 1 : ℕ) ≤ #s • 2 :=
          sum_le_card_nsmul _ _ _ fun k _ ↦ by split_ifs <;> omega
      _ ≤ 2 := by rw [nsmul_eq_mul, Nat.cast_id]; omega
  · obtain ⟨a, b, hab, hs'⟩ := card_eq_two.1 (le_antisymm hcard h)
    have ha : a ∈ s := hs' ▸ mem_insert_self a {b}
    have hb : b ∈ s := hs' ▸ mem_insert_of_mem (mem_singleton_self b)
    have hpair := (add_le_sum hp ha hb hab).trans hsum
    have ha' : ¬T < p a + p j₀ := by linarith [hs b hb]
    have hb' : ¬T < p b + p j₀ := by linarith [hs a ha]
    simp [hs', sum_pair hab, ha', hb']

omit [LinearOrder ι] [Fintype ι] in
/-- Jobs that take more than `T - p j₀ ≥ 0` together have total weight at least `2`, where a job
weighs `2` when it does not fit beside `j₀` within `T` and `1` otherwise: there are at least two
such jobs, or one that does not fit beside `j₀`. -/
private theorem two_le_sum_weight {s : Finset ι} {j₀ : ι} {T : R} (hpj₀ : p j₀ ≤ T)
    (hs : T - p j₀ < ∑ k ∈ s, p k) :
    2 ≤ ∑ k ∈ s, (if T < p k + p j₀ then 2 else 1 : ℕ) := by
  rcases Nat.lt_or_ge #s 2 with h | h
  · rcases Nat.lt_or_ge #s 1 with h' | h'
    · rw [card_eq_zero.1 (Nat.lt_one_iff.1 h'), sum_empty] at hs
      linarith
    · obtain ⟨k, rfl⟩ := card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h) h')
      rw [sum_singleton] at hs
      have hk : T < p k + p j₀ := by linarith
      simp [hk]
  · calc 2 ≤ #s • 1 := by rw [nsmul_eq_mul, Nat.cast_id]; omega
      _ ≤ ∑ k ∈ s, (if T < p k + p j₀ then 2 else 1 : ℕ) :=
        card_nsmul_le_sum _ _ _ fun k _ ↦ by split_ifs <;> omega

omit [Fintype κ] [Nonempty κ] in
/-- The counting step behind Graham's bound for nonincreasing processing times. Let the
processing times be nonnegative and nonincreasing, and let `τ` place the jobs up to `j₀` with
total processing time at most `T` on every machine, where `T < 3 * p j₀`. Then a list schedule
places `j₀` on a machine whose load just after `j₀` is placed is at most `T`.

Give each job weight `2` when it does not fit beside `j₀` within `T`, and weight `1` otherwise.
The jobs up to `j₀` are longer than `T / 3`, so `τ` puts weight at most `2` on every machine. If
the claim failed, every machine would carry weight at least `2` from the jobs before `j₀` in the
list schedule, and the jobs before `j₀` would weigh as much as the jobs up to `j₀`. -/
private theorem IsListSchedule.sum_add_le_of_lt_three_mul [Finite κ] (hσ : IsListSchedule p σ)
    (hp : ∀ j, 0 ≤ p j) (hanti : Antitone p) {j₀ : ι} (τ : ι → κ) {T : R}
    (hτ : ∀ i, ∑ k with k ≤ j₀ ∧ τ k = i, p k ≤ T) (hT : T < 3 * p j₀) :
    ∑ k with k < j₀ ∧ σ k = σ j₀, p k + p j₀ ≤ T := by
  have := Fintype.ofFinite κ
  by_contra! hlt
  set w : ι → ℕ := fun k ↦ if T < p k + p j₀ then 2 else 1 with hw
  have hpj₀ : p j₀ ≤ T := (single_le_sum (fun k _ ↦ hp k) (by simp)).trans (hτ (τ j₀))
  -- summing over the machines, the jobs up to `j₀` weigh at most `2 * m`
  have hle : ∑ k with k ≤ j₀, w k ≤ Fintype.card κ * 2 := by
    have := sum_fiberwise (univ.filter (· ≤ j₀)) τ w
    simp only [filter_filter] at this
    rw [← this, ← card_univ, ← Nat.cast_id #univ, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ ↦ sum_weight_le_two (fun k _ ↦ hp k)
      (fun k hk ↦ hanti (mem_filter.1 hk).2.1) (hτ i) hT
  -- while the jobs before `j₀` weigh at least `2 * m`
  have hge : Fintype.card κ * 2 ≤ ∑ k with k < j₀, w k := by
    have := sum_fiberwise (univ.filter (· < j₀)) σ w
    simp only [filter_filter] at this
    rw [← this, ← card_univ, ← Nat.cast_id #univ, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun i _ ↦ two_le_sum_weight hpj₀ (by linarith [hσ j₀ i])
  have hsplit : ∑ k with k ≤ j₀, w k = ∑ k with k < j₀, w k + w j₀ := by
    rw [show univ.filter (· ≤ j₀) = insert j₀ (univ.filter (· < j₀)) by
      ext k; simp [le_iff_lt_or_eq, or_comm], sum_insert (by simp), add_comm]
  have : 1 ≤ w j₀ := by simp only [hw]; split_ifs <;> omega
  omega

/-- For nonnegative and nonincreasing processing times, a list schedule has makespan at most
that of every assignment `τ` whose makespan is less than three times every processing time. -/
theorem IsListSchedule.makespan_le_of_forall_lt_three_mul (hσ : IsListSchedule p σ)
    (hp : ∀ j, 0 ≤ p j) (hanti : Antitone p) (τ : ι → κ) (h : ∀ j, makespan p τ < 3 * p j) :
    makespan p σ ≤ makespan p τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [makespan_of_isEmpty]
    exact makespan_nonneg hp τ
  obtain ⟨j₀, hj₀⟩ := exists_makespan_le_sum_add hp σ
  exact hj₀.trans (hσ.sum_add_le_of_lt_three_mul hp hanti τ
    (fun i ↦ (sum_filter_le_load hp τ j₀ i).trans (load_le_makespan p τ i)) (h j₀))

/-- *Graham's bound for nonincreasing processing times*: for nonnegative and nonincreasing
processing times on `m` machines, every list schedule has makespan at most `4 / 3 - 1 / (3 * m)`
times the makespan of every assignment `τ`. -/
theorem IsListSchedule.makespan_le_of_antitone (hσ : IsListSchedule p σ) (hp : ∀ j, 0 ≤ p j)
    (hanti : Antitone p) (τ : ι → κ) :
    makespan p σ ≤ (4 / 3 - 1 / (3 * Fintype.card κ)) * makespan p τ := by
  have hm : (1 : R) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hcoef := Nat.one_sub_one_div_cast_nonneg (α := R) (Fintype.card κ)
  have hT := makespan_nonneg hp τ
  have hc : (1 : R) ≤ 4 / 3 - 1 / (3 * Fintype.card κ) := by
    have : 1 / (3 * (Fintype.card κ : R)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [makespan_of_isEmpty]
    exact mul_nonneg (by linarith) hT
  obtain ⟨j₀, hj₀⟩ := exists_makespan_le_sum_add hp σ
  refine hj₀.trans ?_
  rcases le_or_gt (3 * p j₀) (makespan p τ) with h | h
  · -- `j₀` is short, and the estimate behind Graham's `2 - 1 / m` bound suffices
    calc ∑ k with k < j₀ ∧ σ k = σ j₀, p k + p j₀
        ≤ (∑ j, p j) / Fintype.card κ + (1 - 1 / Fintype.card κ) * p j₀ := hσ.sum_add_le hp j₀
      _ ≤ makespan p τ + (1 - 1 / Fintype.card κ) * (makespan p τ / 3) :=
        add_le_add (sum_div_card_le_makespan p τ) (mul_le_mul_of_nonneg_left (by linarith) hcoef)
      _ = (4 / 3 - 1 / (3 * Fintype.card κ)) * makespan p τ := by
        field_simp
        ring
  · -- `j₀` is long, and the list schedule is no worse than `τ` on the jobs up to `j₀`
    exact (hσ.sum_add_le_of_lt_three_mul hp hanti τ
      (fun i ↦ (sum_filter_le_load hp τ j₀ i).trans (load_le_makespan p τ i)) h).trans
      (le_mul_of_one_le_left hT hc)

end Graham

section Tightness

/-- Graham's tightness family on `m` machines: `m * (m - 1)` jobs of processing time `1`,
followed by one job of processing time `m`. -/
def grahamTightTimes [AddMonoidWithOne R] (m : ℕ) (j : Fin (m * (m - 1) + 1)) : R :=
  if (j : ℕ) < m * (m - 1) then 1 else m

theorem grahamTightTimes_of_lt [AddMonoidWithOne R] {m : ℕ} {j : Fin (m * (m - 1) + 1)}
    (hj : (j : ℕ) < m * (m - 1)) : grahamTightTimes (R := R) m j = 1 := by
  simp [grahamTightTimes, hj]

@[simp]
theorem grahamTightTimes_last [AddMonoidWithOne R] (m : ℕ) :
    grahamTightTimes (R := R) m (Fin.last _) = m := by
  simp [grahamTightTimes]

theorem grahamTightTimes_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R] (m : ℕ)
    (j : Fin (m * (m - 1) + 1)) : 0 ≤ grahamTightTimes (R := R) m j := by
  rw [grahamTightTimes]
  split_ifs
  exacts [zero_le_one, Nat.cast_nonneg m]

/-- Before the last job of Graham's tightness family, the load of a machine from the earlier
jobs is the number of earlier jobs on it. -/
private theorem sum_grahamTightTimes [DecidableEq κ] [AddCommMonoidWithOne R] {m : ℕ}
    {σ : Fin (m * (m - 1) + 1) → κ} (j : Fin (m * (m - 1) + 1)) (i : κ) :
    ∑ k with k < j ∧ σ k = i, grahamTightTimes (R := R) m k =
      #{k : Fin (m * (m - 1) + 1) | (k : ℕ) < j ∧ σ k = i} := by
  rw [sum_congr rfl fun k hk ↦ grahamTightTimes_of_lt
    ((Fin.lt_def.1 (mem_filter.1 hk).2.1).trans_le (Nat.lt_succ_iff.1 j.isLt)), sum_const,
    nsmul_one]
  simp only [Fin.lt_def]

/-- The number of jobs before position `t + 1` on a machine `i` is the number before position
`t`, plus one if job `t` lies on `i`. -/
private theorem card_filter_lt_succ [DecidableEq κ] {N : ℕ} (σ : Fin (N + 1) → κ) {t : ℕ}
    (ht : t < N + 1) (i : κ) :
    #{k : Fin (N + 1) | (k : ℕ) < t + 1 ∧ σ k = i} =
      #{k : Fin (N + 1) | (k : ℕ) < t ∧ σ k = i} + if σ ⟨t, ht⟩ = i then 1 else 0 := by
  split_ifs with h
  · rw [← card_insert_of_notMem (a := ⟨t, ht⟩) (by simp)]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    grind
  · rw [add_zero]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and]
    grind

private theorem sub_one_le_of_mul_sub_one_le {m a : ℕ}
    (h : m * (m - 1) ≤ a + (m - 1) * (a + 1)) : m - 1 ≤ a := by
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h ⊢
    by_contra! ha
    nlinarith

private theorem div_lt_of_lt_mul_sub_one_add_one {m j : ℕ} (hm : 0 < m)
    (hj : j < m * (m - 1) + 1) : j / m < m := by
  refine (Nat.div_lt_iff_lt_mul hm).2 (hj.trans_le ?_)
  rcases m with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    nlinarith

/-- The jobs `j` of Graham's tightness family with `j / m = r` take at most `m` in total: for
`r < m - 1` they are at most `m` jobs of processing time `1`, and for `r = m - 1` the last job is
the only one. -/
private theorem sum_grahamTightTimes_div_eq_le [AddCommMonoidWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] {m r : ℕ} (hm : 0 < m) (hr : r < m) :
    ∑ j ∈ univ.filter fun j : Fin (m * (m - 1) + 1) ↦ (j : ℕ) / m = r,
      grahamTightTimes (R := R) m j ≤ m := by
  by_cases hr' : r = m - 1
  · -- only the last job has `j / m = m - 1`
    have : ({j | (j : ℕ) / m = r} : Finset (Fin (m * (m - 1) + 1))) = {Fin.last _} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_last, hr']
      refine ⟨fun h ↦ le_antisymm (Nat.lt_succ_iff.1 j.isLt) ?_, fun h ↦ ?_⟩
      · have := Nat.div_mul_le_self (j : ℕ) m
        rw [h] at this
        linarith [Nat.mul_comm m (m - 1)]
      · rw [h, Nat.mul_div_cancel_left _ hm]
    rw [this, sum_singleton, grahamTightTimes_last]
  · -- the jobs with `j / m = r < m - 1` have processing time `1`, and there are at most `m`
    have hlt : ∀ j : Fin (m * (m - 1) + 1), (j : ℕ) / m = r → (j : ℕ) < m * (m - 1) := by
      intro j hj
      have h1 := Nat.lt_div_mul_add (a := (j : ℕ)) hm
      have h2 : ((j : ℕ) / m + 1) * m ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
      rw [add_mul, one_mul] at h2
      linarith [Nat.mul_comm m (m - 1)]
    rw [sum_congr rfl fun j hj ↦ grahamTightTimes_of_lt (hlt j (mem_filter.1 hj).2), sum_const,
      nsmul_one]
    refine Nat.mono_cast ?_
    calc #{j : Fin (m * (m - 1) + 1) | (j : ℕ) / m = r} ≤ #(range m) := by
          refine card_le_card_of_injOn (fun j ↦ (j : ℕ) % m)
            (fun j _ ↦ mem_coe.2 (mem_range.2 (Nat.mod_lt _ hm))) fun j hj j' hj' h ↦ ?_
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
          rw [Fin.ext_iff, ← Nat.div_add_mod (j : ℕ) m, ← Nat.div_add_mod (j' : ℕ) m, hj, hj']
          exact congrArg _ h
      _ = m := card_range m

/-- The jobs before the last one, `N` in number, are spread over the machines. -/
private theorem sum_card_filter_val_lt_last [Fintype κ] [DecidableEq κ] {N : ℕ}
    (σ : Fin (N + 1) → κ) : ∑ i, #{k : Fin (N + 1) | (k : ℕ) < N ∧ σ k = i} = N := by
  have := card_eq_sum_card_fiberwise (f := σ)
    (s := ({k | (k : ℕ) < N} : Finset (Fin (N + 1)))) (t := univ) fun _ _ ↦ mem_coe.2 (mem_univ _)
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_succ _)] at this
  simpa only [filter_filter] using this.symm

/-- A list schedule of Graham's tightness family places each job on a machine that carries the
fewest earlier jobs. -/
private theorem IsListSchedule.card_filter_le_grahamTightTimes [DecidableEq κ]
    [AddCommMonoidWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R] [CharZero R]
    {m : ℕ} {σ : Fin (m * (m - 1) + 1) → κ}
    (hσ : IsListSchedule (grahamTightTimes (R := R) m) σ) (j : Fin (m * (m - 1) + 1)) (i : κ) :
    #{k : Fin (m * (m - 1) + 1) | (k : ℕ) < j ∧ σ k = σ j} ≤
      #{k : Fin (m * (m - 1) + 1) | (k : ℕ) < j ∧ σ k = i} := by
  have := hσ j i
  rwa [sum_grahamTightTimes, sum_grahamTightTimes, Nat.cast_le] at this

/-- While a list schedule of Graham's tightness family places the unit jobs, the numbers of jobs
on two machines differ by at most one. -/
private theorem IsListSchedule.card_filter_le_add_one_grahamTightTimes [DecidableEq κ]
    [AddCommMonoidWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R] [CharZero R]
    {m : ℕ} {σ : Fin (m * (m - 1) + 1) → κ}
    (hσ : IsListSchedule (grahamTightTimes (R := R) m) σ) {t : ℕ} (ht : t ≤ m * (m - 1))
    (i i' : κ) :
    #{k : Fin (m * (m - 1) + 1) | (k : ℕ) < t ∧ σ k = i} ≤
      #{k : Fin (m * (m - 1) + 1) | (k : ℕ) < t ∧ σ k = i'} + 1 := by
  induction t generalizing i i' with
  | zero => simp
  | succ t ih =>
    have ht' : t < m * (m - 1) + 1 := by omega
    rw [card_filter_lt_succ σ ht', card_filter_lt_succ σ ht']
    have h1 := ih (by omega) i i'
    have h2 := hσ.card_filter_le_grahamTightTimes ⟨t, ht'⟩ i'
    simp only at h2
    split_ifs with hi hi'
    · omega
    · subst hi
      omega
    · omega
    · omega

variable [Fintype κ] [Nonempty κ] [DecidableEq κ] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- Graham's tightness family has an assignment of makespan `m` on `m` machines. -/
theorem exists_makespan_grahamTightTimes_eq :
    ∃ τ : Fin (Fintype.card κ * (Fintype.card κ - 1) + 1) → κ,
      makespan (grahamTightTimes (R := R) (Fintype.card κ)) τ = Fintype.card κ := by
  set m := Fintype.card κ
  have hm : 0 < m := Fintype.card_pos
  let e := Fintype.equivFin κ
  -- the jobs `r * m, …, r * m + m - 1` go to the `r`-th machine for `r < m - 1`, and the last
  -- job goes to the remaining machine
  refine ⟨fun j ↦ e.symm ⟨(j : ℕ) / m, div_lt_of_lt_mul_sub_one_add_one hm j.isLt⟩,
    le_antisymm (makespan_le_iff.2 fun i ↦ ?_) ?_⟩
  · rw [load_def]
    simp_rw [Equiv.symm_apply_eq, Fin.ext_iff]
    exact sum_grahamTightTimes_div_eq_le hm (e i).isLt
  · simpa using le_makespan (grahamTightTimes_nonneg (R := R) m) _ (Fin.last _)

/-- The lower bound of `IsListSchedule.makespan_grahamTightTimes`, for `m` the number of
machines. -/
private theorem IsListSchedule.two_mul_sub_one_le_makespan_grahamTightTimes {m : ℕ}
    (hm : Fintype.card κ = m) {σ : Fin (m * (m - 1) + 1) → κ}
    (hσ : IsListSchedule (grahamTightTimes (R := R) m) σ) :
    (2 * m - 1 : R) ≤ makespan (grahamTightTimes (R := R) m) σ := by
  have hm0 : 0 < m := hm ▸ Fintype.card_pos
  -- the last job goes on a machine `i₀` that carries the fewest unit jobs, `a` of them
  set i₀ := σ (Fin.last _)
  set a := #{k : Fin (m * (m - 1) + 1) | (k : ℕ) < m * (m - 1) ∧ σ k = i₀}
  -- every other machine carries at most `a + 1` of the `m * (m - 1)` unit jobs, so `m - 1 ≤ a`
  have hupper : m * (m - 1) ≤ a + (m - 1) * (a + 1) := by
    conv_lhs => rw [← sum_card_filter_val_lt_last σ, ← add_sum_erase univ _ (mem_univ i₀)]
    refine Nat.add_le_add_left ((sum_le_card_nsmul _ _ (a + 1) fun i _ ↦
      hσ.card_filter_le_add_one_grahamTightTimes (R := R) le_rfl i i₀).trans ?_) a
    simp [hm]
  have ha : m - 1 ≤ a := sub_one_le_of_mul_sub_one_le hupper
  have hload : load (grahamTightTimes (R := R) m) σ i₀ = a + m := by
    rw [load_eq_sum_add fun k _ ↦ Fin.le_last k, sum_grahamTightTimes, grahamTightTimes_last,
      Fin.val_last]
  calc (2 * m - 1 : R) = ((m - 1 : ℕ) : R) + m := by
        rw [Nat.cast_sub hm0]
        ring
    _ ≤ a + m := by gcongr
    _ = load (grahamTightTimes (R := R) m) σ i₀ := hload.symm
    _ ≤ makespan (grahamTightTimes (R := R) m) σ := load_le_makespan _ _ _

/-- *Graham's bound is attained*: on `m` machines, every list schedule of Graham's tightness
family has makespan `2 * m - 1`, which is `2 - 1 / m` times the makespan `m` of the assignment
of `exists_makespan_grahamTightTimes_eq`. -/
theorem IsListSchedule.makespan_grahamTightTimes
    {σ : Fin (Fintype.card κ * (Fintype.card κ - 1) + 1) → κ}
    (hσ : IsListSchedule (grahamTightTimes (R := R) (Fintype.card κ)) σ) :
    makespan (grahamTightTimes (R := R) (Fintype.card κ)) σ = 2 * Fintype.card κ - 1 := by
  refine le_antisymm ?_ (hσ.two_mul_sub_one_le_makespan_grahamTightTimes rfl)
  obtain ⟨τ, hτ⟩ := exists_makespan_grahamTightTimes_eq (R := R) (κ := κ)
  calc makespan (grahamTightTimes (R := R) (Fintype.card κ)) σ
      ≤ (2 - 1 / Fintype.card κ) * makespan (grahamTightTimes (R := R) (Fintype.card κ)) τ :=
        hσ.makespan_le (grahamTightTimes_nonneg _) τ
    _ = 2 * (Fintype.card κ : R) - 1 := by
      rw [hτ]
      field_simp

end Tightness

section AntitoneTightness

/-- Graham's tightness family for nonincreasing processing times on `m ≥ 1` machines: two jobs
of each processing time `2 * m - 1, 2 * m - 2, …, m + 1`, followed by three jobs of processing
time `m`. Job `j` has processing time `max m (2 * m - 1 - j / 2)`. -/
def grahamAntitoneTightTimes [NatCast R] (m : ℕ) (j : Fin (2 * m + 1)) : R :=
  (max m (2 * m - 1 - (j : ℕ) / 2) : ℕ)

theorem grahamAntitoneTightTimes_def [NatCast R] (m : ℕ) (j : Fin (2 * m + 1)) :
    grahamAntitoneTightTimes (R := R) m j = (max m (2 * m - 1 - (j : ℕ) / 2) : ℕ) :=
  (rfl)

@[simp]
theorem grahamAntitoneTightTimes_last [NatCast R] (m : ℕ) :
    grahamAntitoneTightTimes (R := R) m (Fin.last _) = m := by
  rw [grahamAntitoneTightTimes_def, Fin.val_last]
  congr 1
  omega

theorem grahamAntitoneTightTimes_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R] (m : ℕ)
    (j : Fin (2 * m + 1)) : 0 ≤ grahamAntitoneTightTimes (R := R) m j :=
  Nat.cast_nonneg _

theorem antitone_grahamAntitoneTightTimes [AddMonoidWithOne R] [PartialOrder R] [AddLeftMono R]
    [ZeroLEOneClass R] (m : ℕ) : Antitone (grahamAntitoneTightTimes (R := R) m) := by
  intro j j' h
  simp only [grahamAntitoneTightTimes_def]
  exact Nat.mono_cast (by have := Fin.le_iff_val_le_val.1 h; omega)

/-- The machine of job `j` in an assignment of Graham's tightness family for nonincreasing
processing times of makespan `3 * m`: the jobs `r` and `2 * m - 3 - r` share the machine `r` for
`r < m - 1`, and the last three jobs share the machine `m - 1`. -/
private def grahamAntitoneTightMachine (m j : ℕ) : ℕ :=
  if j < 2 * m - 2 then min j (2 * m - 3 - j) else m - 1

private theorem grahamAntitoneTightMachine_lt {m j : ℕ} (hm : 0 < m) :
    grahamAntitoneTightMachine m j < m := by
  rw [grahamAntitoneTightMachine]
  split_ifs <;> omega

/-- Each machine of `grahamAntitoneTightMachine` carries jobs of total processing time
`3 * m`. -/
private theorem sum_grahamAntitoneTightTimes_three_mul [AddCommMonoidWithOne R] {m r : ℕ}
    (hr : r < m) :
    ∑ j ∈ univ.filter fun j : Fin (2 * m + 1) ↦ grahamAntitoneTightMachine m j = r,
      grahamAntitoneTightTimes (R := R) m j = ((3 * m : ℕ) : R) := by
  simp only [grahamAntitoneTightTimes_def, ← Nat.cast_sum]
  congr 1
  rcases Nat.lt_or_ge r (m - 1) with hr' | hr'
  · -- the machine `r < m - 1` carries the jobs `r` and `2 * m - 3 - r`
    have hs : univ.filter (fun j : Fin (2 * m + 1) ↦ grahamAntitoneTightMachine m j = r) =
        {⟨r, by omega⟩, ⟨2 * m - 3 - r, by omega⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      rw [grahamAntitoneTightMachine]
      split_ifs <;> omega
    rw [hs, sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
    dsimp only
    omega
  · -- the machine `m - 1` carries the last three jobs
    have hs : univ.filter (fun j : Fin (2 * m + 1) ↦ grahamAntitoneTightMachine m j = r) =
        {⟨2 * m - 2, by omega⟩, ⟨2 * m - 1, by omega⟩, ⟨2 * m, by omega⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      rw [grahamAntitoneTightMachine]
      split_ifs <;> omega
    rw [hs, sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
      sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
    dsimp only
    omega

/-- Pairing job `k` with job `2 * m - 1 - k` among the first `2 * m` jobs of Graham's tightness
family for nonincreasing processing times gives every machine `r < m` the total processing time
`3 * m - 1`. -/
private theorem sum_grahamAntitoneTightTimes_castSucc [AddCommMonoidWithOne R] {m r : ℕ}
    (hr : r < m) :
    ∑ k ∈ univ.filter fun k : Fin (2 * m) ↦ min (k : ℕ) (2 * m - 1 - k) = r,
      grahamAntitoneTightTimes (R := R) m k.castSucc = ((3 * m - 1 : ℕ) : R) := by
  simp only [grahamAntitoneTightTimes_def, Fin.val_castSucc, ← Nat.cast_sum]
  congr 1
  have hs : univ.filter (fun k : Fin (2 * m) ↦ min (k : ℕ) (2 * m - 1 - k) = r) =
      {⟨r, by omega⟩, ⟨2 * m - 1 - r, by omega⟩} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [hs, sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
  dsimp only
  omega

variable [Fintype κ] [Nonempty κ] [DecidableEq κ] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- On `m` machines, Graham's tightness family for nonincreasing processing times has an
assignment that puts load `3 * m` on every machine. -/
private theorem exists_load_grahamAntitoneTightTimes_eq {m : ℕ} (hm : Fintype.card κ = m) :
    ∃ τ : Fin (2 * m + 1) → κ, ∀ i, load (grahamAntitoneTightTimes (R := R) m) τ i = 3 * m := by
  have hm0 : 0 < m := hm ▸ Fintype.card_pos
  let e := (Fintype.equivFin κ).trans (finCongr hm)
  refine ⟨fun j ↦ e.symm ⟨_, grahamAntitoneTightMachine_lt (j := j) hm0⟩, fun i ↦ ?_⟩
  rw [load_def]
  simp_rw [Equiv.symm_apply_eq, Fin.ext_iff]
  rw [sum_grahamAntitoneTightTimes_three_mul (e i).isLt]
  push_cast
  -- the two sides differ only in the path to the `NatCast R` instance
  rfl

omit [IsStrictOrderedRing R] in
/-- Graham's tightness family for nonincreasing processing times has an assignment of makespan
`3 * m` on `m` machines. -/
theorem exists_makespan_grahamAntitoneTightTimes_eq :
    ∃ τ : Fin (2 * Fintype.card κ + 1) → κ,
      makespan (grahamAntitoneTightTimes (R := R) (Fintype.card κ)) τ = 3 * Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := exists_load_grahamAntitoneTightTimes_eq (R := R) (κ := κ) rfl
  refine ⟨τ, le_antisymm (makespan_le_iff.2 fun i ↦ (hτ i).le) ?_⟩
  rw [← hτ (Classical.arbitrary κ)]
  exact load_le_makespan _ _ _

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- On `m` machines, the first `2 * m` jobs of Graham's tightness family for nonincreasing
processing times have an assignment that puts load `3 * m - 1` on every machine: pair job `k`
with job `2 * m - 1 - k`. -/
private theorem exists_load_grahamAntitoneTightTimes_castSucc_eq {m : ℕ}
    (hm : Fintype.card κ = m) :
    ∃ τ : Fin (2 * m) → κ, ∀ i,
      load (grahamAntitoneTightTimes (R := R) m ∘ Fin.castSucc) τ i = 3 * m - 1 := by
  have hm0 : 0 < m := hm ▸ Fintype.card_pos
  let e := (Fintype.equivFin κ).trans (finCongr hm)
  refine ⟨fun k ↦ e.symm ⟨min (k : ℕ) (2 * m - 1 - k), by omega⟩, fun i ↦ ?_⟩
  rw [load_def]
  simp_rw [Equiv.symm_apply_eq, Fin.ext_iff, Function.comp_apply]
  rw [sum_grahamAntitoneTightTimes_castSucc (e i).isLt, Nat.cast_sub (by omega)]
  push_cast
  -- the two sides differ only in the path to the `NatCast R` instance
  rfl

/-- In a list schedule of Graham's tightness family for nonincreasing processing times on `m`
machines, the machine of the last job carries load at least `3 * m - 1` from the earlier
jobs. -/
private theorem IsListSchedule.le_sum_grahamAntitoneTightTimes {m : ℕ}
    (hm : Fintype.card κ = m) {σ : Fin (2 * m + 1) → κ}
    (hσ : IsListSchedule (grahamAntitoneTightTimes (R := R) m) σ) :
    (3 * m - 1 : R) ≤ ∑ k with k < Fin.last _ ∧ σ k = σ (Fin.last _),
      grahamAntitoneTightTimes (R := R) m k := by
  obtain ⟨τ, hτ⟩ := exists_load_grahamAntitoneTightTimes_castSucc_eq (R := R) hm
  set p := grahamAntitoneTightTimes (R := R) m
  have hm0 : 0 < m := hm ▸ Fintype.card_pos
  have hτm : makespan (p ∘ Fin.castSucc) τ = 3 * m - 1 :=
    le_antisymm (makespan_le_iff.2 fun i ↦ (hτ i).le) (hτ (Classical.arbitrary κ) ▸
      load_le_makespan _ _ _)
  -- the jobs before the last one form a list schedule, of makespan at most `3 * m - 1`
  have hσ' : IsListSchedule (p ∘ Fin.castSucc) (σ ∘ Fin.castSucc) := by
    have := hσ.comp Fin.castSuccOrderEmb (by
      rw [Fin.coe_castSuccOrderEmb, Fin.range_castSucc]
      exact fun a b hba ha ↦ lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hba) ha)
    rwa [Fin.coe_castSuccOrderEmb] at this
  have hmk : makespan (p ∘ Fin.castSucc) (σ ∘ Fin.castSucc) ≤ 3 * m - 1 := by
    rw [← hτm]
    refine hσ'.makespan_le_of_forall_lt_three_mul (fun k ↦ grahamAntitoneTightTimes_nonneg _ _)
      ((antitone_grahamAntitoneTightTimes m).comp_monotone Fin.strictMono_castSucc.monotone) τ
      fun k ↦ ?_
    have : (m : R) ≤ p k.castSucc := by
      simp only [p, grahamAntitoneTightTimes_def]
      exact_mod_cast le_max_left _ _
    rw [hτm, Function.comp_apply]
    linarith
  -- the loads before the last job are at most `3 * m - 1` and add up to `m * (3 * m - 1)`
  have hpre : ∀ i, ∑ k with k < Fin.last _ ∧ σ k = i, p k =
      load (p ∘ Fin.castSucc) (σ ∘ Fin.castSucc) i := by
    intro i
    simp [load_def, sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_lt_last]
  have htot : ∑ i, load (p ∘ Fin.castSucc) (σ ∘ Fin.castSucc) i = m * (3 * m - 1) := by
    rw [sum_load, ← sum_load (p ∘ Fin.castSucc) τ]
    simp only [hτ, sum_const, card_univ, hm, nsmul_eq_mul]
  set i₀ := σ (Fin.last _)
  have hrest : ∑ i ∈ univ.erase i₀, load (p ∘ Fin.castSucc) (σ ∘ Fin.castSucc) i ≤
      (m - 1) * (3 * m - 1) := by
    calc ∑ i ∈ univ.erase i₀, load (p ∘ Fin.castSucc) (σ ∘ Fin.castSucc) i
        ≤ #(univ.erase i₀) • (3 * m - 1 : R) :=
          sum_le_card_nsmul _ _ _ fun i _ ↦ (load_le_makespan _ _ i).trans hmk
      _ = (m - 1) * (3 * m - 1) := by
        rw [card_erase_of_mem (mem_univ _), card_univ, hm, nsmul_eq_mul, Nat.cast_sub hm0,
          Nat.cast_one]
  rw [← add_sum_erase univ _ (mem_univ i₀)] at htot
  rw [hpre]
  linarith

/-- *Graham's bound for nonincreasing processing times is attained*: on `m` machines, every list
schedule of Graham's tightness family has makespan `4 * m - 1`, which is `4 / 3 - 1 / (3 * m)`
times the makespan `3 * m` of the assignment of
`exists_makespan_grahamAntitoneTightTimes_eq`. -/
theorem IsListSchedule.makespan_grahamAntitoneTightTimes
    {σ : Fin (2 * Fintype.card κ + 1) → κ}
    (hσ : IsListSchedule (grahamAntitoneTightTimes (R := R) (Fintype.card κ)) σ) :
    makespan (grahamAntitoneTightTimes (R := R) (Fintype.card κ)) σ =
      4 * Fintype.card κ - 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨τ, hτ⟩ := exists_makespan_grahamAntitoneTightTimes_eq (R := R) (κ := κ)
    refine (hσ.makespan_le_of_antitone (grahamAntitoneTightTimes_nonneg _)
      (antitone_grahamAntitoneTightTimes _) τ).trans (le_of_eq ?_)
    have hm : (0 : R) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    rw [hτ]
    field_simp
  · calc (4 * Fintype.card κ - 1 : R)
        ≤ ∑ k with k < Fin.last _ ∧ σ k = σ (Fin.last _),
            grahamAntitoneTightTimes (R := R) (Fintype.card κ) k +
          grahamAntitoneTightTimes (R := R) (Fintype.card κ) (Fin.last _) := by
          rw [grahamAntitoneTightTimes_last]
          linarith [hσ.le_sum_grahamAntitoneTightTimes rfl]
      _ = load (grahamAntitoneTightTimes (R := R) (Fintype.card κ)) σ (σ (Fin.last _)) :=
          (load_eq_sum_add fun k _ ↦ Fin.le_last k).symm
      _ ≤ makespan (grahamAntitoneTightTimes (R := R) (Fintype.card κ)) σ :=
          load_le_makespan _ _ _

end AntitoneTightness

end TauCeti
