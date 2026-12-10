/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.RecordLaw
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-!
# Observations of a frozen hidden Markov model

A fair binary hidden state stays fixed forever. At each time the emission equals the hidden
state with probability `3/4`. Given the state, emissions are independent. In the observed
process the probability of another zero after two zeros is `7/10`, whereas after one followed
by zero it is `1/2`. Thus the most recent observation alone does not determine the prediction.

The calculation uses the joint law of state and observation records and then projects out
the hidden coordinates.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace TauCeti.Examples.HMMFrozen
noncomputable section

private def fair : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private def noisy (i : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (if i = j then 3 / 4 else 1 / 4)) (by
    fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [← ENNReal.ofReal_add])

private def model := HMM.ofPMF fair PMF.pure noisy

/-- Probability of the observed word under the pair-process law. -/
private noncomputable def wordMass {n : ℕ} (y : Fin (n + 1) → Fin 2) : ℝ≥0∞ :=
  model.jointLaw.map (Prod.snd ∘ HMM.records n) {y}

private theorem wordMass_eq {n : ℕ} (y : Fin (n + 1) → Fin 2) :
    wordMass y = ∑ x : Fin (n + 1) → Fin 2,
      (∏ i, noisy (x i) (y i)) *
        (fair (x 0) * ∏ i : Fin n, PMF.pure (x i.castSucc) (x i.succ)) := by
  rw [wordMass, ← Measure.map_map measurable_snd (HMM.measurable_records n),
    model.jointLaw_map_records_eq_compProd,
    Measure.map_apply measurable_snd (measurableSet_singleton _)]
  rw [← Set.univ_prod, Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton _),
    Measure.restrict_univ, lintegral_fintype]
  apply Finset.sum_congr rfl
  intro x _
  rw [HMM.recordEmissionKernel_apply, Measure.pi_singleton, HMM.fst_comp_records]
  change _ * (model.jointLaw.map ((fun z (i : Fin (n + 1)) ↦ z i.val) ∘
    (fun p t ↦ (p t).1))) {x} = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), model.jointLaw_map_states,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp [model]

private lemma sum_words_succ {n : ℕ} (f : (Fin (n + 1) → Fin 2) → ℝ≥0∞) :
    ∑ x, f x = (∑ z, f (Fin.cons 0 z)) + ∑ z, f (Fin.cons 1 z) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 2),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private lemma sum_words_zero (f : (Fin 0 → Fin 2) → ℝ≥0∞) :
    ∑ x, f x = f Fin.elim0 := Fintype.sum_unique _

private lemma cons_two (a : Fin 2) (z : Fin 2 → Fin 2) :
    Fin.cons (α := fun _ : Fin 3 ↦ Fin 2) a z 2 = z 1 := rfl

local macro "compute_mass" : tactic => `(tactic|
  (rw [wordMass_eq]
   simp only [sum_words_succ, sum_words_zero, Fin.prod_univ_succ, Fin.prod_univ_zero]
   norm_num [fair, noisy, PMF.ofFintype_apply, PMF.pure_apply, Fin.castSucc_zero,
     cons_two, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]))

/-- The observation process obtained by projecting the joint trajectory law. -/
noncomputable def obsLaw : Measure (ℕ → Fin 2) := model.jointLaw.map fun p t ↦ (p t).2

/-- History with first observation b and second observation zero. -/
private def history (b : Fin 2) : Set (ℕ → Fin 2) := {y | y 0 = b ∧ y 1 = 0}

/-- The next observation is zero. -/
private def nextA : Set (ℕ → Fin 2) := {y | y 2 = 0}

private lemma history_measurable (b : Fin 2) : MeasurableSet (history b) := by
  change MeasurableSet (((fun y : ℕ → Fin 2 ↦ y 0) ⁻¹' {b}) ∩
    ((fun y : ℕ → Fin 2 ↦ y 1) ⁻¹' {0}))
  exact ((measurable_pi_apply 0) (measurableSet_singleton b)).inter
    ((measurable_pi_apply 1) (measurableSet_singleton 0))

private lemma history_mass (b : Fin 2) : obsLaw (history b) = wordMass ![b, 0] := by
  rw [obsLaw, Measure.map_apply (by fun_prop) (history_measurable b), wordMass,
    Measure.map_apply (measurable_snd.comp (HMM.measurable_records _)) (measurableSet_singleton _)]
  congr 1
  ext p
  simp [history, funext_iff, Fin.forall_fin_succ]

private lemma next_history_mass (b : Fin 2) : obsLaw (history b ∩ nextA) =
    wordMass ![b, 0, 0] := by
  have hm : MeasurableSet nextA := (measurable_pi_apply 2) (measurableSet_singleton 0)
  rw [obsLaw, Measure.map_apply (by fun_prop) ((history_measurable b).inter hm), wordMass,
    Measure.map_apply (measurable_snd.comp (HMM.measurable_records _)) (measurableSet_singleton _)]
  congr 1
  ext p
  simp [history, nextA, funext_iff, Fin.forall_fin_succ, and_assoc]

/-- The two positive-probability histories end in the same symbol but predict different laws. -/
theorem conditional_predictions :
    obsLaw[{y | y 2 = 0} | {y | y 0 = 0 ∧ y 1 = 0}] = ENNReal.ofReal (7 / 10) ∧
      obsLaw[{y | y 2 = 0} | {y | y 0 = 1 ∧ y 1 = 0}] = ENNReal.ofReal (1 / 2) := by
  change obsLaw[nextA | history 0] = _ ∧ obsLaw[nextA | history 1] = _
  have haa : wordMass ![0, 0] = ENNReal.ofReal (5 / 16) := by compute_mass
  have hba : wordMass ![1, 0] = ENNReal.ofReal (3 / 16) := by compute_mass
  have haaa : wordMass ![0, 0, 0] = ENNReal.ofReal (7 / 32) := by compute_mass
  have hbaa : wordMass ![1, 0, 0] = ENNReal.ofReal (3 / 32) := by compute_mass
  simp only [cond_apply (history_measurable _), history_mass, next_history_mass,
    haa, hba, haaa, hbaa]
  norm_num [← ENNReal.ofReal_inv_of_pos, ← ENNReal.ofReal_mul]

/-- No prediction assigned to the shared last observation fits both positive-mass histories. -/
theorem no_common_prediction :
    ¬ ∃ p : ℝ≥0∞, ∀ b : Fin 2, obsLaw[{y | y 2 = 0} | {y | y 0 = b ∧ y 1 = 0}] = p := by
  rintro ⟨p, hp⟩
  have h := (hp 0).trans (hp 1).symm
  rw [conditional_predictions.1, conditional_predictions.2] at h
  norm_num at h

end
end TauCeti.Examples.HMMFrozen
