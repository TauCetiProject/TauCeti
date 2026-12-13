/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.HitBefore
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
public import TauCeti.Probability.Process.SuccessiveVisits

/-!
# Visits before hitting a set

The tail of the number of visits to a state before entrance into a set factors into
the probability of reaching the state first and a power of the probability of returning
before entrance. This gives the diagonal Green function for a walk killed on a set.
Both times can be infinite, and a tie at infinity counts as neither event.

We adapt the successive-visit argument of
`MeasureTheory.Measure.markovChainLaw_setOf_successiveVisit_ne_top` in
`TauCeti.Probability.MarkovChain.Visits`. At each visit we restrict the strong Markov
property to the event that the killing set has not yet been reached.

See Levin and Peres, *Markov chains and mixing times*, second edition, Lemma 9.6.
-/

public section

open ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*}

/-- On paths still alive at time `n`, the next visit beats killing exactly when the
shifted path visits the state at a positive time before it is killed. -/
private theorem return_before_shift (x : ℕ → α) (a : α) (B : Set α) (n : ℕ)
    (h : WithTop.some n < Function.hittingAfter x B 0) :
    Function.hittingAfter x {a} (n + 1) < Function.hittingAfter x B 0 ↔
      Function.hittingAfter ((shift α)^[n] x) {a} 1 <
        Function.hittingAfter ((shift α)^[n] x) B 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hx : x 0 ∉ B := fun hx => by
      rw [Function.hittingAfter_eq_start hx] at h
      simp at h
    have he := hittingAfter_succ_of_notMem (u := fun i (y : ℕ → α) => y i)
      (ω := x) (m := 0) (s := B) hx
    rw [← he, hittingAfter_coord_succ B] at h ⊢
    rw [WithTop.coe_add, WithTop.coe_one, WithTop.add_lt_add_iff_right WithTop.one_ne_top] at h
    rw [hittingAfter_coord_succ, WithTop.add_lt_add_iff_right WithTop.one_ne_top,
      Function.iterate_succ_apply]
    exact ih _ h

private theorem next_visit_before_hitting (a : α) (B : Set α) (k : ℕ) :
    stoppedValue (fun n => (shift α)^[n]) (successiveVisit (fun n x => x n) a k) ⁻¹'
        {x | Function.hittingAfter x {a} 1 < Function.hittingAfter x B 0} ∩
      {x | successiveVisit (fun n x => x n) a k x < Function.hittingAfter x B 0} =
      {x | successiveVisit (fun n x => x n) a (k + 1) x < Function.hittingAfter x B 0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  have hle := successiveVisit_monotone (fun n (x : ℕ → α) => x n) a x (Nat.le_succ k)
  by_cases h : successiveVisit (fun n (x : ℕ → α) => x n) a k x < Function.hittingAfter x B 0
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
    rw [and_iff_left h, successiveVisit_succ_eq_hittingAfter hn.symm]
    rw [← hn] at h
    simp only [stoppedValue, ← hn, WithTop.untopD_coe]
    exact (return_before_shift x a B n h).symm
  · exact iff_of_false (fun p => h p.2) (fun p => h (hle.trans_lt p))

variable [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α) (κ : Kernel α α)
  [IsMarkovKernel κ] (a : α) {B : Set α}

/-- The mass of paths that visit `a` more than `k` times before hitting `B` is the mass
of paths reaching `a` first times the `k`th power of the probability of returning before
hitting `B`. Time zero counts, and a visit at the killing time does not. -/
theorem markovChainLaw_setOf_lt_encard_before_hittingAfter (hB : MeasurableSet B) (k : ℕ) :
    markovChainLaw ν κ {x | (k : ℕ∞) <
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x B 0 ∧ x n = a}.encard} =
      markovChainLaw ν κ {x | Function.hittingAfter x {a} 0 < Function.hittingAfter x B 0} *
        markovChainLaw (dirac a) κ
          {x | Function.hittingAfter x {a} 1 < Function.hittingAfter x B 0} ^ k := by
  simp_rw [← successiveVisit_lt_iff_lt_encard (X := fun n (x : ℕ → α) => x n)]
  induction k with
  | zero => simp [successiveVisit_zero]
  | succ k ih =>
    let σ := successiveVisit (fun n (x : ℕ → α) => x n) a k
    have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) σ :=
      Filtration.adapted_piLE.isStoppingTime_successiveVisit (measurableSet_singleton a) k
    have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α))
        (fun x => Function.hittingAfter x B 0) :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter hB
    have hA : MeasurableSet[hσ.measurableSpace] {x | σ x < Function.hittingAfter x B 0} := by
      simpa only [Set.compl_ofPred, not_le] using (hτ.measurableSet_stopping_time_le hσ).compl
    have hlaw := markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul ν κ hσ
      hA (y := a) fun x hx => by
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hx.2
        simp only [stoppedValue, ← hn, WithTop.untopD_coe]
        exact (successiveVisit_eq_coe_iff.mp hn.symm).1
    rw [Set.inter_eq_left.mpr (fun x hx => LT.lt.ne_top hx)] at hlaw
    have hθ : Measurable (stoppedValue (fun n => (shift α)^[n]) σ) :=
      measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hσ.measurable'
    have hE := measurableSet_hittingAfter_coord_lt (measurableSet_singleton a) hB 1 0
    rw [← next_visit_before_hitting, ← restrict_apply (hE.preimage hθ), ← map_apply hθ hE,
      hlaw, smul_apply, smul_eq_mul, pow_succ, ← mul_assoc, ← ih]

end MeasureTheory.Measure
