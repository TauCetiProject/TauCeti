/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.SuccessiveVisits

/-!
# Visits before hitting a set

The mass of paths that visit `a` more than `k` times before hitting a set factors into
the mass of paths reaching `a` first and the `k`th power of the probability of returning
before entrance. Summing gives
`MeasureTheory.Measure.lintegral_encard_before_hittingAfter_eq_markovChainLaw`.
For initial measure `dirac a`, summing these tails yields the diagonal
Green function of the killed walk at `a`.
Both times can be infinite, and a tie at infinity counts as neither event.

The proof adapts the successive-visit strong Markov argument to a random horizon by
restricting at each visit to the event that the killing set has not yet been reached;
specializing to `B = ∅` recovers the unrestricted visit tail and mean in
`TauCeti.Probability.MarkovChain.Visits`.

See Levin and Peres, *Markov chains and mixing times*, second edition, Lemma 9.6.
-/

public section

open ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-- The number of visits to `a` strictly before the first hit of `B` at or after time `m`
is measurable on path space. -/
theorem TauCeti.Probability.measurable_encard_before_hittingAfter {α : Type*}
    [MeasurableSpace α] {a : α} {B : Set α} (ha : MeasurableSet ({a} : Set α))
    (hB : MeasurableSet B) (m : ℕ) :
    Measurable fun x : ℕ → α =>
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x B m ∧ x n = a}.encard :=
  measurable_encard_setOf_lt_and_eq (fun n => measurable_pi_apply n) ha
    (measurable_hittingAfter_coord hB m)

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
    rw [stoppedValue_of_eq hn.symm]
    rw [Nat.add_comm n 1, hittingAfter_coord_add {a} 1 n,
      hittingAfter_eq_hittingAfter_shift_iterate_add (s := B) (x := x) (m := 0) (n := n)
        (by rw [zero_add]; exact h.le), WithTop.add_lt_add_iff_right (by simp)]
  · exact iff_of_false (fun p => h p.2) (fun p => h (hle.trans_lt p))

variable [MeasurableSpace α] (ν : Measure α) (κ : Kernel α α)
  [IsMarkovKernel κ] {a : α} {B : Set α}

/-- The mass of paths that visit `a` more than `k` times before hitting `B` is the mass
of paths reaching `a` first times the `k`th power of the probability of returning before
hitting `B`. Time zero counts, and a visit at the killing time does not. -/
theorem markovChainLaw_setOf_lt_encard_before_hittingAfter
    (ha : MeasurableSet ({a} : Set α)) (hB : MeasurableSet B) (k : ℕ) :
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
      Filtration.adapted_piLE.isStoppingTime_successiveVisit ha k
    have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α))
        (fun x => Function.hittingAfter x B 0) :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter hB
    have hA : MeasurableSet[hσ.measurableSpace] {x | σ x < Function.hittingAfter x B 0} := by
      simpa only [Set.compl_ofPred, not_le] using (hτ.measurableSet_stopping_time_le hσ).compl
    have hlaw := markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul ν κ hσ
      hA (y := a) fun _ hx => stoppedValue_successiveVisit hx.2
    rw [Set.inter_eq_left.mpr (fun x hx => LT.lt.ne_top hx)] at hlaw
    have hθ : Measurable (stoppedValue (fun n => (shift α)^[n]) σ) :=
      measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hσ.measurable'
    have hE := measurableSet_hittingAfter_coord_lt ha hB 1 0
    rw [← next_visit_before_hitting, ← restrict_apply (hE.preimage hθ), ← map_apply hθ hE,
      hlaw, smul_apply, smul_eq_mul, pow_succ, ← mul_assoc, ← ih]

/-- The integral of the number of visits to `a` strictly before hitting `B`, including time
zero, is the mass of paths reaching `a` first divided by one minus the probability of
returning to `a` before hitting `B`. The quotient is in `ℝ≥0∞`, with `0 / 0 = 0`. -/
theorem lintegral_encard_before_hittingAfter_eq_markovChainLaw
    (ha : MeasurableSet ({a} : Set α)) (hB : MeasurableSet B) :
    ∫⁻ x, ({n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x B 0 ∧ x n = a}.encard : ℝ≥0∞)
        ∂markovChainLaw ν κ =
      markovChainLaw ν κ {x | Function.hittingAfter x {a} 0 < Function.hittingAfter x B 0} /
        (1 - markovChainLaw (dirac a) κ
          {x | Function.hittingAfter x {a} 1 < Function.hittingAfter x B 0}) := by
  rw [lintegral_enat_eq_tsum]
  · simp_rw [markovChainLaw_setOf_lt_encard_before_hittingAfter ν κ ha hB]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]
  · intro k
    exact measurableSet_lt measurable_const (measurable_encard_before_hittingAfter ha hB 0)

end MeasureTheory.Measure
