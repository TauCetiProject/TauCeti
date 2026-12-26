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
import TauCeti.Probability.Process.StoppedValue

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
* `TauCeti.stoppedValue_lastSuccessReward_eq_indicator`: the reward collected at a random time is
  the indicator of the event where it is `1`; for a random time with finite values, this is the
  event of stopping on the last success.
* `TauCeti.integral_stoppedValue_lastSuccessReward`: the expected reward collected at a measurable
  random time is the probability of that event.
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

/-- The reward collected at a random time `τ` takes only the values `0` and `1`, so it is the
indicator of the event where it is `1`. When `τ` has finite values, this is the event of stopping
on the last success; where `τ ω = ⊤`, `stoppedValue` reads the reward at the default index. -/
theorem stoppedValue_lastSuccessReward_eq_indicator {τ : Ω → WithTop ℕ} :
    stoppedValue (lastSuccessReward n A) τ =
      {ω | stoppedValue (lastSuccessReward n A) τ ω = 1}.indicator 1 := by
  ext ω
  -- `stoppedValue u τ ω` is by definition `u (τ ω).untopA ω`.
  unfold stoppedValue
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs with h
  · exact h
  · exact (lastSuccessReward_apply_eq_zero_or_eq_one (i := (τ ω).untopA) ω).resolve_right h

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

/-- The expected reward collected at a measurable random time `τ` is the probability of the event
where it is `1`, which for `τ` with finite values is the event of stopping on the last success. -/
theorem integral_stoppedValue_lastSuccessReward (hA : ∀ j < n, MeasurableSet (A j))
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫ ω, stoppedValue (lastSuccessReward n A) τ ω ∂μ =
      μ.real {ω | stoppedValue (lastSuccessReward n A) τ ω = 1} := by
  have hW : MeasurableSet {ω | stoppedValue (lastSuccessReward n A) τ ω = 1} :=
    measurable_stoppedValue_of_countable
      (fun _ ↦ measurable_lastSuccessReward fun j hj ↦ hA j (Finset.mem_Ico.1 hj).2) hτ
      (measurableSet_singleton 1)
  rw [← integral_indicator_one hW, ← stoppedValue_lastSuccessReward_eq_indicator]

end TauCeti
