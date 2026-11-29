/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.InformationTheory.PartitionEntropy.CompProd

/-!
# Entropy of a stationary Markov shift

A stationary one-sided Markov chain on a finite alphabet has entropy equal to the stationary
average of the transition entropy. The finite prefix entropy starts at the initial entropy and
increases by the same transition entropy at each step. The coordinate-zero label is a generator.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Topology Set
open scoped ENNReal Function

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  {π : Measure S} [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ]

omit [MeasurableSingletonClass S] [IsProbabilityMeasure π] in
private theorem markovChainLaw_map_eval_of_stationary (hπ : κ.Invariant π) (n : ℕ) :
    (markovChainLaw π κ).map (fun x ↦ x n) = π := by
  induction n with
  | zero => exact markovChainLaw_map_eval_zero _ _
  | succ n ih => rw [markovChainLaw_map_eval_succ, ih, hπ.def]

/-- Under a stationary Markov law, extending a nonempty prefix by one coordinate adds the
stationary mean of the transition entropy. -/
theorem countablePartitionEntropy_markovChainLaw_prefix_succ [Countable S] (hπ : κ.Invariant π)
    (n : ℕ) :
    countablePartitionEntropy (markovChainLaw π κ) (fun x (i : Fin (n + 2)) ↦ x i.val) =
      countablePartitionEntropy (markovChainLaw π κ) (fun x (i : Fin (n + 1)) ↦ x i.val) +
        ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  let ρ := markovChainLaw π κ
  let f (x : ℕ → S) (i : Fin (n + 1)) := x i.val
  let g (x : ℕ → S) := (f x, x (n + 1))
  let l (x : Fin (n + 1) → S) := x (Fin.last n)
  let e : (Fin (n + 2) → S) ≃ (Fin (n + 1) → S) × S :=
    (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ S)).symm.trans (Equiv.prodComm _ _)
  have he : e ∘ (fun (x : ℕ → S) (i : Fin (n + 2)) ↦ x i.val) = g := rfl
  have hf : Measurable f := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val
  have hg : Measurable g := hf.prodMk (measurable_pi_apply (n + 1))
  have hl : Measurable l := measurable_pi_apply (Fin.last n)
  have hm : (ρ.map f).map l = π := by
    rw [Measure.map_map hl hf]
    exact markovChainLaw_map_eval_of_stationary hπ n
  have hmap : ρ.map g = (ρ.map f) ⊗ₘ κ.comap l hl :=
    markovChainLaw_map_prefix_succ_eq_compProd π κ n
  rw [← countablePartitionEntropy_comp_of_injective (μ := ρ) _ e.injective, he]
  have hg' : countablePartitionEntropy ρ g = countablePartitionEntropy (ρ.map g) id :=
    countablePartitionEntropy_comp_of_measurePreserving (hg.measurePreserving _) measurable_id
  have hf' : countablePartitionEntropy ρ f = countablePartitionEntropy (ρ.map f) id :=
    countablePartitionEntropy_comp_of_measurePreserving (hf.measurePreserving _) measurable_id
  have : IsProbabilityMeasure (ρ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2
    inferInstance
  rw [hg', hmap, countablePartitionEntropy_id_compProd, hf']
  simp only [Kernel.comap_apply]
  rw [← lintegral_map (measurable_of_countable (fun s ↦ countablePartitionEntropy (κ s) id)) hl, hm]

/-- The entropy of a nonempty prefix is the base entropy plus the number of transitions times
the stationary mean transition entropy. -/
theorem countablePartitionEntropy_markovChainLaw_prefix [Countable S] (hπ : κ.Invariant π)
    (n : ℕ) :
    countablePartitionEntropy (markovChainLaw π κ) (fun x (i : Fin (n + 1)) ↦ x i.val) =
      countablePartitionEntropy π id + n * ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  induction n with
  | zero =>
    have he : (fun (x : ℕ → S) (i : Fin 1) ↦ x i.val) =
        Function.const (Fin 1) ∘ fun (x : ℕ → S) ↦ x 0 := by
      funext x i
      fin_cases i
      rfl
    have hm : MeasurePreserving (fun x : ℕ → S ↦ x 0) (markovChainLaw π κ) π :=
      ⟨measurable_pi_apply 0, markovChainLaw_map_eval_zero _ _⟩
    rw [he, countablePartitionEntropy_comp_of_injective _ Function.const_injective]
    simpa only [Nat.cast_zero, zero_mul, add_zero, Function.id_comp] using
      countablePartitionEntropy_comp_of_measurePreserving hm measurable_id
  | succ n ih =>
    rw [countablePartitionEntropy_markovChainLaw_prefix_succ hπ n, ih, Nat.cast_succ, add_mul,
      one_mul, add_assoc]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem iteratedPartitionLabel_shift_eval_zero (n : ℕ) :
    iteratedPartitionLabel (shift S) (fun x : ℕ → S ↦ x 0) n = fun x i ↦ x i.val := by
  funext x i
  simp

/-- The coordinate-zero label of a stationary finite-state Markov shift has rate equal to the
stationary average transition entropy. -/
theorem partitionEntropyRate_markovShift [Finite S] (hπ : κ.Invariant π) :
    partitionEntropyRate (markovChainLaw π κ) (shift S) (fun x : ℕ → S ↦ x 0) =
      ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  let := Fintype.ofFinite S
  let A := countablePartitionEntropy π id
  let B := ∫⁻ s, countablePartitionEntropy (κ s) id ∂π
  have hA : A ≠ ∞ := countablePartitionEntropy_ne_top _ _
  have hB : B ≠ ∞ := by
    unfold B
    rw [lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun s _ ↦ ENNReal.mul_ne_top
      (countablePartitionEntropy_ne_top _ _) (measure_ne_top _ _)
  have ha : Tendsto (fun n : ℕ ↦ A / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hA)).comp
        (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [ENNReal.ofReal_one] at h
    refine h.congr fun n ↦ ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ← Nat.cast_succ, ENNReal.ofReal_natCast]
  have hb : Tendsto (fun n : ℕ ↦ B * ((n : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞))) atTop (𝓝 B) := by
    simpa only [mul_one] using ENNReal.Tendsto.const_mul hratio (Or.inr hB)
  refine tendsto_nhds_unique ((tendsto_partitionEntropyRate
    hπ.measurePreserving_shift_markovChainLaw (measurable_pi_apply 0)).comp
      (tendsto_add_atTop_nat 1)) ?_
  have hlim := ha.add hb
  rw [zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  simp only [Function.comp_apply, iteratedPartitionLabel_shift_eval_zero,
    countablePartitionEntropy_markovChainLaw_prefix hπ]
  rw [ENNReal.add_div, mul_comm (n : ℝ≥0∞)]
  simp only [div_eq_mul_inv, mul_assoc, A, B]

/-- **Stationary Markov shift entropy.** The entropy of a stationary one-sided Markov chain on
a finite state space is the entropy of its transition probabilities averaged under the stationary
law. Terms with zero state or transition mass contribute zero. -/
theorem measureEntropy_markovShift [Fintype S] (hπ : κ.Invariant π) :
    measureEntropy (markovChainLaw π κ) (shift S) =
      ∑ i, π {i} * ∑ j, ENNReal.ofReal (Real.negMulLog ((κ i).real {j})) := by
  have hgen (s : Set (ℕ → S)) (hs : MeasurableSet s) :
      ∃ t : Set (ℕ → S), MeasurableSet[⨆ k : ℕ,
        MeasurableSpace.comap (fun x : ℕ → S ↦ ((shift S)^[k] x) 0) inferInstance] t ∧
          s =ᵐ[markovChainLaw π κ] t := by
    refine ⟨s, ?_, Eventually.of_forall fun _ ↦ Iff.rfl⟩
    have heq : (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → S ↦ ((shift S)^[k] x) 0)
        inferInstance) = (inferInstance : MeasurableSpace (ℕ → S)) := by
      rw [MeasurableSpace.pi]
      refine iSup_congr fun k ↦ ?_
      congr 1
      funext x
      simp only [shift_iterate_apply, zero_add]
    rwa [heq]
  rw [measureEntropy_eq_partitionEntropyRate_of_generator
    hπ.measurePreserving_shift_markovChainLaw (measurable_pi_apply 0)
    (countablePartitionEntropy_ne_top _ _) hgen, partitionEntropyRate_markovShift hπ,
    lintegral_fintype]
  simp only [countablePartitionEntropy_def, tsum_fintype, preimage_id]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end TauCeti
