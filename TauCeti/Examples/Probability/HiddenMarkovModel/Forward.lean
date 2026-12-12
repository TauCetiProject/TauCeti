/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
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

/-- Both starting states have mass one half. -/
@[simp] theorem model_init_apply (s : Fin 2) : model.init s = ENNReal.ofReal (1 / 2) := by
  simp [model, fair, PMF.ofFintype_apply]

/-- The state stays fixed with probability three quarters. -/
@[simp] theorem model_trans_apply (s t : Fin 2) :
    model.trans s t = ENNReal.ofReal (if s = t then 3 / 4 else 1 / 4) := by
  simp [model, noisy, PMF.ofFintype_apply]

/-- Observing the hidden state has probability three quarters. -/
@[simp] theorem coe_model_dens (s y : Fin 2) :
    (model.dens s y : ℝ≥0∞) = ENNReal.ofReal (if s = y then 3 / 4 else 1 / 4) :=
  HMM.coe_ofPMF_dens fair noisy noisy s y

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
  norm_num [HMM.likelihood_def, tsum_fintype, Fin.sum_univ_two,
    model, obs,
    fair, noisy, PMF.ofFintype_apply, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

end TauCeti.Examples.HMMForward
