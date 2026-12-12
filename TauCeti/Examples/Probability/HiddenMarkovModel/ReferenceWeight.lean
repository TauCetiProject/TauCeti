/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Reference.Weight
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# One observation law with two different likelihoods

The one-state, one-symbol example in the Baum–Welch monotonicity check compares likelihoods
relative to counting measure and to half counting measure. The emission law is identical in
the two descriptions, although the likelihood ratio grows exponentially with record length.
-/

public section
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples.HMMReferenceWeight

private noncomputable def singletonModel : HMM Unit Unit :=
  HMM.ofPMF (PMF.pure ()) (fun _ ↦ PMF.pure ()) (fun _ ↦ PMF.pure ())

private theorem single_forward (n : ℕ) (s : Unit) :
    singletonModel.forward (fun _ ↦ ()) n s = 1 := by
  induction n generalizing s with
  | zero => simp [HMM.forward_zero, singletonModel]
  | succ n ih =>
    rw [HMM.forward_succ]
    simp only [tsum_fintype, Fintype.sum_unique, ih, one_mul]
    simp [singletonModel]

/-- Counting and half-counting references give likelihoods one and 2^(n+1), respectively,
for models with exactly the same emission law at every state. -/
theorem exists_same_emission_likelihood_pow_two :
    ∃ M M' : HMM Unit Unit, M.ref = Measure.count ∧ M'.ref = (2⁻¹ : ℝ≥0∞) • M.ref ∧
      (∀ s, M'.ref.withDensity (fun v ↦ (M'.dens s v : ℝ≥0∞)) =
        M.ref.withDensity (fun v ↦ (M.dens s v : ℝ≥0∞))) ∧
      ∀ n : ℕ, M.likelihood (fun _ ↦ ()) n = 1 ∧ M'.likelihood (fun _ ↦ ()) n = 2 ^ (n + 1) := by
  let M' := singletonModel.reweightReference (fun _ ↦ (2 : ℝ≥0)⁻¹) measurable_const
    (fun _ ↦ by norm_num)
  refine ⟨singletonModel, M', by simp [singletonModel], ?_, ?_, ?_⟩
  · rw [HMM.reweightReference_ref, withDensity_const]
    norm_num
  · exact singletonModel.withDensity_reweightReference_dens _ _ _
  · intro n
    have h : singletonModel.likelihood (fun _ ↦ ()) n = 1 := by
      rw [HMM.likelihood_def, tsum_fintype, Fintype.sum_unique, single_forward]
    refine ⟨h, ?_⟩
    rw [HMM.reweightReference_likelihood, h, mul_one]
    norm_num [Finset.prod_const]

end TauCeti.Examples.HMMReferenceWeight
