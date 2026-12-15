/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.SuccessiveVisits

/-!
# Visits before hitting a set

The tail of the number of visits to a state before entrance into a set factors into
the probability of reaching the state first and a power of the probability of returning
before entrance. Summing these tails yields the diagonal Green function of the killed walk.
Both times can be infinite, and a tie at infinity counts as neither event.

The proof adapts the successive-visit strong Markov argument to a random horizon by
restricting at each visit to the event that the killing set has not yet been reached;
specializing to `B = ∅` recovers the unrestricted visit tail in
`TauCeti.Probability.MarkovChain.Visits`.

See Levin and Peres, *Markov chains and mixing times*, second edition, Lemma 9.6.
-/

public section

open ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*}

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
    have hB_eq : Function.hittingAfter x B (0 + n) = Function.hittingAfter x B 0 :=
      le_antisymm (Function.le_hittingAfter fun s _ hs =>
        Function.hittingAfter_le_of_mem
          (by
            rw [Nat.zero_add]
            exact not_lt.mp fun hlt => Function.notMem_of_lt_hittingAfter (Nat.zero_le s)
              ((WithTop.coe_lt_coe.mpr hlt).trans h) hs) hs)
        (Function.hittingAfter_start_monotone x B (Nat.zero_le _))
    rw [← hB_eq, Nat.add_comm n 1, hittingAfter_coord_add {a} 1 n,
      hittingAfter_coord_add B 0 n, WithTop.add_lt_add_iff_right (by simp)]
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
