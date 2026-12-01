/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.RecordLaw
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-!
# Forward weights for a noisy two-state hidden Markov model

The initial state is fair. Each transition stays put with probability 3/4, and each emission
reports the hidden state correctly with probability 3/4. The observation record is (0, 0, 1).
-/

public section

noncomputable section

namespace TauCeti.Examples.HMMForward

open scoped ENNReal

private def fair : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private def noisy (i : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (if i = j then 3 / 4 else 1 / 4)) (by
    fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [← ENNReal.ofReal_add])

/-- A fair initial state with independent 1/4-error transition and emission channels. -/
def model := HMM.ofPMF fair noisy noisy
/-- The observation sequence starts with two zeros, followed by ones. -/
def obs (t : ℕ) : Fin 2 := if t < 2 then 0 else 1

/-- The forward weights and likelihoods at all three prefixes of the observation record. -/
theorem forward_likelihood_two_state :
    model.forward obs 0 0 = ENNReal.ofReal (3 / 8) ∧
    model.forward obs 0 1 = ENNReal.ofReal (1 / 8) ∧
    model.forward obs 1 0 = ENNReal.ofReal (15 / 64) ∧
    model.forward obs 1 1 = ENNReal.ofReal (3 / 64) ∧
    model.forward obs 2 0 = ENNReal.ofReal (3 / 64) ∧
    model.forward obs 2 1 = ENNReal.ofReal (9 / 128) ∧
    model.likelihood obs 0 = ENNReal.ofReal (1 / 2) ∧
    model.likelihood obs 1 = ENNReal.ofReal (9 / 32) ∧
    model.likelihood obs 2 = ENNReal.ofReal (15 / 128) := by
  norm_num [HMM.likelihood_eq_tsum_forward, HMM.forward_succ, tsum_fintype, Fin.sum_univ_two,
    model, obs,
    fair, noisy, PMF.ofFintype_apply, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

open MeasureTheory

private instance : SigmaFinite model.ref := by
  rw [model, HMM.ofPMF_ref]
  infer_instance

/-- In the noisy example the all-zero hidden record and observed (0,0,1) have mass 81/2048.
Summing out the hidden record gives observed mass 15/128. -/
theorem finiteRecordLaw_two_state :
    model.finiteRecordLaw 2 ({fun _ : Fin 3 ↦ (0 : Fin 2)} ×ˢ {fun i : Fin 3 ↦ obs i}) =
      ENNReal.ofReal (81 / 2048) ∧
    (model.finiteRecordLaw 2).map Prod.snd {fun i : Fin 3 ↦ obs i} =
      ENNReal.ofReal (15 / 128) := by
  constructor
  · rw [HMM.finiteRecordLaw_singleton_prod _ _ (measurableSet_singleton _), lintegral_singleton]
    norm_num [HMM.jointDensity_succ, model, obs, fair, noisy, PMF.ofFintype_apply, Fin.clamp,
      ← ENNReal.ofReal_mul]
  · rw [HMM.finiteRecordLaw_map_snd, withDensity_apply _ (measurableSet_singleton _),
      lintegral_singleton]
    norm_num [HMM.likelihood_eq_tsum_forward, HMM.forward_succ, tsum_fintype, Fin.sum_univ_two,
      model, obs, fair, noisy, PMF.ofFintype_apply, Fin.clamp, ← ENNReal.ofReal_mul,
      ← ENNReal.ofReal_add]

/-- A deterministic model that always starts at zero and reports its unchanged state. -/
def frozen := HMM.ofPMF (PMF.pure (0 : Fin 2)) PMF.pure PMF.pure

private instance : SigmaFinite frozen.ref := by
  rw [frozen, HMM.ofPMF_ref]
  infer_instance

/-- At time zero an impossible emission has zero mass. A later hidden-state change has
zero mass even when all observations match their hidden states. -/
theorem finiteRecordLaw_zero_cases :
    frozen.finiteRecordLaw 0 ({fun _ : Fin 1 ↦ (0 : Fin 2)} ×ˢ {fun _ : Fin 1 ↦ (1 : Fin 2)}) =
      0 ∧
    frozen.finiteRecordLaw 1 ({(id : Fin 2 → Fin 2)} ×ˢ {(id : Fin 2 → Fin 2)}) = 0 := by
  constructor <;>
    rw [HMM.finiteRecordLaw_singleton_prod _ _ (measurableSet_singleton _), lintegral_singleton]
  · simp [frozen, PMF.pure_apply]
  · norm_num [HMM.jointDensity_succ, frozen, PMF.pure_apply, Fin.clamp]

end TauCeti.Examples.HMMForward
