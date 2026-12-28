/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Invariant

/-!
# Occupation before a return to the starting state

For any initial measure, the occupation measure strictly before an almost surely finite
stopping time is invariant if the chain returns to its start almost surely at that time.
This extends `IsRecurrent.invariant_cycleOccupation` beyond the first return.
For a counting-measure-irreducible chain with measurable singletons and invariant
probability, the occupation measure is that probability scaled by the integral of
the stopping time against the path law. For a probability start this is the mean time.
Here the stopping time may be infinite, provided the chain almost surely returns to its
start whenever the time is finite.

See Levin and Peres, *Markov chains and mixing times*, second edition, Lemma 10.5
and Remark 10.6, equation (10.13).
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]
  {T : (ℕ → α) → WithTop ℕ}

/-- Applying one transition to the occupation measure before a stopping time counts
the states one step later, with the same cutoff on the original times. -/
theorem comp_occupationMeasure (ν : Measure α)
    (hT : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) T) :
    κ ∘ₘ (markovChainLaw ν κ).occupationMeasure (fun n ω => ω n) T =
      (markovChainLaw ν κ).occupationMeasure (fun n ω => ω (n + 1)) T := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable,
    Measure.lintegral_occupationMeasure (fun n => (measurable_pi_apply n).aemeasurable)
      (κ.measurable_coe hs).aemeasurable,
    Measure.occupationMeasure_apply (fun n => (measurable_pi_apply (n + 1)).aemeasurable) hs]
  refine tsum_congr fun n => ?_
  have h := Measure.markovChainLaw_inter_preimage_eval_add ν κ n 1 (hT.measurableSet_gt n) hs
  rw [Set.inter_comm, pow_one] at h
  simpa only [Nat.cast_withTop, Set.inter_def, Set.mem_ofPred_eq, Set.mem_preimage] using h.symm

variable {ν : Measure α}

/-- For any initial measure, occupation before an almost surely finite stopping time
is invariant if the chain returns to its starting state almost surely. It suffices
that for each measurable set, the initial and final states almost surely agree on
membership. Time zero is allowed. -/
theorem invariant_occupationMeasure_of_returns
    (hT : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) T)
    (hfin : ∀ᵐ ω ∂markovChainLaw ν κ, T ω ≠ ⊤)
    (hret : ∀ s : Set α, MeasurableSet s → ∀ᵐ ω ∂markovChainLaw ν κ,
      ∀ n : ℕ, T ω = n → (ω n ∈ s ↔ ω 0 ∈ s)) :
    κ.Invariant ((markovChainLaw ν κ).occupationMeasure (fun n ω => ω n) T) := by
  classical
  rw [Invariant, κ.comp_occupationMeasure _ hT]
  ext s hs
  rw [Measure.occupationMeasure_apply_eq_lintegral_encard
        (fun n => (measurable_pi_apply (n + 1)).aemeasurable)
        (fun _ => (measurableSet_lt measurable_const hT.measurable').nullMeasurableSet) hs,
      Measure.occupationMeasure_apply_eq_lintegral_encard
        (fun n => (measurable_pi_apply n).aemeasurable)
        (fun _ => (measurableSet_lt measurable_const hT.measurable').nullMeasurableSet) hs]
  apply lintegral_congr_ae
  filter_upwards [hfin, hret s hs] with ω ht hr
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ht
  have hend := hr k ((Nat.cast_withTop k).trans hk).symm
  -- Shifting the count drops time zero and adds time k.
  have visits (P : ℕ → Prop) :
      {n : ℕ | P n ∧ (n : WithTop ℕ) < T ω} = ↑((Finset.range k).filter P) := by
    ext n
    simp [← hk, and_comm]
  rw [visits (fun n => ω (n + 1) ∈ s), visits (fun n => ω n ∈ s)]
  simp only [Set.encard_coe_eq_coe_finsetCard, Finset.card_filter]
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => if ω i ∈ s then 1 else 0),
      if_congr hend rfl rfl]

/-- For a counting-measure-irreducible chain with measurable singletons and invariant
probability `π`, take any initial measure `ν`. Suppose almost surely that whenever the
stopping time `T` is finite, the chain is back at its start at `T`. The occupation measure
before `T` is `π` scaled by the integral of `T` against the path law. This extends Levin
and Peres, Lemma 10.5 and Remark 10.6, to arbitrary initial measures and stopping times
that may be infinite. -/
theorem occupationMeasure_eq_lintegral_smul_of_returns [MeasurableSingletonClass α]
    [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hT : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) T)
    (hret : ∀ᵐ ω ∂markovChainLaw ν κ, ∀ n : ℕ, T ω = n → ω n = ω 0) :
    (markovChainLaw ν κ).occupationMeasure (fun n ω => ω n) T =
      (∫⁻ ω, ENat.toENNReal (T ω) ∂markovChainLaw ν κ) • π := by
  rw [← Measure.occupationMeasure_univ (X := fun n (ω : ℕ → α) => ω n)
    (fun n => (measurable_pi_apply n).aemeasurable)
    (fun _ => (measurableSet_lt measurable_const hT.measurable').nullMeasurableSet)]
  by_cases hfin : ∀ᵐ ω ∂markovChainLaw ν κ, T ω ≠ ⊤
  · refine (κ.invariant_occupationMeasure_of_returns hT hfin ?_).eq_measure_univ_smul hπ
    intro s _
    filter_upwards [hret] with ω hr n hn
    rw [hr n hn]
  -- On paths with infinite cutoff, recurrence gives infinitely many visits to every state.
  have := countable_of_isIrreducible_count (κ := κ)
  refine Measure.ext_of_singleton fun x => ?_
  set ρ := (markovChainLaw ν κ).occupationMeasure (fun n ω => ω n) T
  have hx : ρ {x} = ∞ := by
    rw [Measure.occupationMeasure_apply_eq_lintegral_encard
      (fun n => (measurable_pi_apply n).aemeasurable)
      (fun _ => (measurableSet_lt measurable_const hT.measurable').nullMeasurableSet)
      (measurableSet_singleton x)]
    simp only [Set.mem_singleton_iff, and_comm (a := _ = x)]
    by_contra h
    apply hfin
    have hm := measurable_encard_setOf_lt_and_eq (fun n => measurable_pi_apply n)
      (measurableSet_singleton x) hT.measurable'
    filter_upwards [ae_lt_top (Measurable.of_discrete.comp hm) h,
      (hπ.isPositiveRecurrent x).isRecurrent.ae_forall_infinite_setOf_eq ν]
      with ω hw hω ht
    exact hw.ne (by simp [ht, (hω x).encard_eq])
  have hu : ρ Set.univ = ∞ := top_unique (hx.ge.trans (measure_mono (Set.subset_univ _)))
  rw [smul_apply, smul_eq_mul, hx, hu,
    ENNReal.top_mul (hπ.apply_singleton_pos x).ne']

end ProbabilityTheory.Kernel
