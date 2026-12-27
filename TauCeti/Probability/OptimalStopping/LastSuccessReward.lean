/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Notation.Indicator
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# The reward for stopping on the last success

Trials `0, …, n - 1` are observed one at a time, trial `j` being a success on the event `A j`. The
reward for stopping at `i` is `TauCeti.lastSuccessReward n A i`, the indicator that `i < n`,
trial `i` is a success and no later trial before `n` is. The secretary problem (success: the
candidate is relatively best) and Bruss's odds problem (success: an indicator equals `1`) both
use this reward.

## Main definitions

* `TauCeti.lastSuccessReward n A`: the indicator that trial `i < n` is the last success before `n`.

## Main results

* `TauCeti.lastSuccessReward_of_le`: there is no reward for stopping at or after the horizon.
* `TauCeti.lastSuccessReward_apply_eq_one_iff`, `TauCeti.lastSuccessReward_apply_eq_zero_iff`:
  stopping at `i` wins exactly when trial `i < n` is the last success before `n`, and loses
  otherwise.
* `TauCeti.lastSuccessReward_apply_eq_zero_or_eq_one`: the reward takes only the values `0` and
  `1`.
* `TauCeti.integral_stoppedValue_lastSuccessReward`: the expected reward collected at an
  almost everywhere measurable random time is the probability of the event where it is `1`; for a
  random time with finite values, this is the event of stopping on the last success.
* `TauCeti.measurable_lastSuccessReward`, `TauCeti.aemeasurable_lastSuccessReward`: the reward at
  `i` is (almost everywhere) measurable when the success events of trials `i, …, n - 1` are
  measurable (null-measurable).
* `TauCeti.integrable_lastSuccessReward`: under the same null-measurability, the reward at `i` is
  integrable for a finite measure.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n i : ℕ} {A : ℕ → Set Ω}

/-- The reward for stopping on the last success, trial `j` being a success on the event `A j`: the
indicator that `i < n`, trial `i` is a success and no later trial before `n` is. It is `0` for
`i ≥ n`. -/
noncomputable def lastSuccessReward (n : ℕ) (A : ℕ → Set Ω) (i : ℕ) : Ω → ℝ :=
  {ω | i < n ∧ ω ∈ A i ∧ ∀ j ∈ Finset.Ioo i n, ω ∉ A j}.indicator 1

/-- The reward for stopping on the last success as an indicator. -/
theorem lastSuccessReward_def (n : ℕ) (A : ℕ → Set Ω) (i : ℕ) :
    lastSuccessReward n A i =
      {ω | i < n ∧ ω ∈ A i ∧ ∀ j ∈ Finset.Ioo i n, ω ∉ A j}.indicator 1 :=
  (rfl)

/-- There is no reward for stopping after the last trial. -/
@[simp]
theorem lastSuccessReward_of_le (h : n ≤ i) : lastSuccessReward n A i = 0 := by
  ext ω
  simp [lastSuccessReward_def, Nat.not_lt.2 h]

/-- Stopping at `i` wins exactly when `i < n`, trial `i` succeeds and every later trial before `n`
fails. -/
@[simp]
theorem lastSuccessReward_apply_eq_one_iff {ω : Ω} :
    lastSuccessReward n A i ω = 1 ↔ i < n ∧ ω ∈ A i ∧ ∀ j ∈ Finset.Ioo i n, ω ∉ A j := by
  rw [lastSuccessReward_def, Set.indicator_eq_one_iff_mem, Set.mem_ofPred_eq]

/-- Stopping at `i` loses exactly when `i ≥ n`, trial `i` fails or a later trial before `n`
succeeds. -/
@[simp]
theorem lastSuccessReward_apply_eq_zero_iff {ω : Ω} :
    lastSuccessReward n A i ω = 0 ↔ i < n → ω ∈ A i → ∃ j ∈ Finset.Ioo i n, ω ∈ A j := by
  rw [lastSuccessReward_def, Set.indicator_eq_zero_iff_notMem, Set.mem_ofPred_eq]
  simp [and_assoc]

/-- The reward takes only the values `0` and `1`. -/
theorem lastSuccessReward_apply_eq_zero_or_eq_one (ω : Ω) :
    lastSuccessReward n A i ω = 0 ∨ lastSuccessReward n A i ω = 1 := by
  rw [lastSuccessReward_def]
  exact Set.indicator_eq_zero_or_self _ _ ω

/-- Before the horizon, the reward is the indicator that trial `i` succeeds and every later trial
before `n` fails. -/
theorem lastSuccessReward_of_lt (h : i < n) :
    lastSuccessReward n A i = (A i ∩ ⋂ j ∈ Finset.Ioo i n, (A j)ᶜ).indicator 1 := by
  rw [lastSuccessReward_def]
  congr 1
  ext ω
  simp [h]

/-- The reward at `i` is measurable when the success events of trials `i, …, n - 1` are. -/
theorem measurable_lastSuccessReward (hA : ∀ j ∈ Finset.Ico i n, MeasurableSet (A j)) :
    Measurable (lastSuccessReward n A i) := by
  rcases lt_or_ge i n with hi | hi
  · rw [lastSuccessReward_of_lt hi]
    exact measurable_one.indicator ((hA i (Finset.mem_Ico.2 ⟨le_rfl, hi⟩)).inter
      (Finset.measurableSet_biInter _ fun j hj ↦ (hA j (Finset.Ioo_subset_Ico_self hj)).compl))
  · rw [lastSuccessReward_of_le hi]
    exact measurable_zero

/-- The reward at `i` is almost everywhere measurable when the success events of trials
`i, …, n - 1` are null-measurable. -/
theorem aemeasurable_lastSuccessReward (hA : ∀ j ∈ Finset.Ico i n, NullMeasurableSet (A j) μ) :
    AEMeasurable (lastSuccessReward n A i) μ := by
  rcases lt_or_ge i n with hi | hi
  · rw [lastSuccessReward_of_lt hi]
    exact measurable_one.aemeasurable.indicator₀ ((hA i (Finset.mem_Ico.2 ⟨le_rfl, hi⟩)).inter
      (Finset.nullMeasurableSet_biInter _ fun j hj ↦ (hA j (Finset.Ioo_subset_Ico_self hj)).compl))
  · rw [lastSuccessReward_of_le hi]
    exact aemeasurable_zero

/-- The reward at `i` is integrable for a finite measure when the success events of trials
`i, …, n - 1` are null-measurable. -/
theorem integrable_lastSuccessReward [IsFiniteMeasure μ]
    (hA : ∀ j ∈ Finset.Ico i n, NullMeasurableSet (A j) μ) :
    Integrable (lastSuccessReward n A i) μ :=
  .of_bound (aemeasurable_lastSuccessReward hA).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ ω).trans (by simp))

/-- The expected reward collected at an almost everywhere measurable random time `τ` is the
probability of the event where it is `1`, which for `τ` with finite values is the event of stopping
on the last success. The success events need only be null-measurable. -/
theorem integral_stoppedValue_lastSuccessReward (hA : ∀ j < n, NullMeasurableSet (A j) μ)
    {τ : Ω → WithTop ℕ} (hτ : AEMeasurable τ μ) :
    ∫ ω, stoppedValue (lastSuccessReward n A) τ ω ∂μ =
      μ.real {ω | stoppedValue (lastSuccessReward n A) τ ω = 1} := by
  -- `stoppedValue u τ ω` is by definition `u (τ ω).untopA ω`, the process at a random index.
  have hR : AEMeasurable (stoppedValue (lastSuccessReward n A) τ) μ :=
    (WithTop.measurable_untopA.comp_aemeasurable hτ).eval_selector_of_countable fun _ _ ↦
      aemeasurable_lastSuccessReward fun j hj ↦ hA j (Finset.mem_Ico.1 hj).2
  have hW : NullMeasurableSet {ω | stoppedValue (lastSuccessReward n A) τ ω = 1} μ :=
    hR.nullMeasurableSet_preimage (measurableSet_singleton 1)
  -- The reward takes only the values 0 and 1.
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator₀ hW]
  exact congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂μ) <| Set.eq_indicator_one_of_eq_zero_or_eq_one
    fun ω ↦ lastSuccessReward_apply_eq_zero_or_eq_one (i := (τ ω).untopA) ω

end TauCeti
