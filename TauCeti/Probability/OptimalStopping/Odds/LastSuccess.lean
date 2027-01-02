/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Distributions.Bernoulli.UniqueSuccess
public import TauCeti.Probability.OptimalStopping.LastSuccessReward
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Stopping on the last success from a fixed trial

A gambler watches trials `0, …, n - 1` one at a time, trial `j` being a success when the
observation `X j` lies in a set `S` (in Bruss's setting, an indicator equal to `1`), and wins by
stopping on the last success: the reward for stopping at `i` is
`TauCeti.lastSuccessReward n (fun j ↦ {ω | X j ω ∈ S}) i`.

The rule that stops on the first success from a fixed trial `k < n` on, or at the last trial
`n - 1` if there is none, wins exactly when there is exactly one success among trials
`k, …, n - 1`. So, when the success events `{X j ∈ S}`, `k ≤ j < n`, are independent and
null-measurable with probabilities `p j`, its expected reward is `TauCeti.oneSuccessProb p k n`.
Bruss's odds theorem assumes more: the success indicators of all trials `0, …, n - 1` are
independent. Under that assumption it says that one of these rules, started at a threshold
determined by the odds `p j / (1 - p j)` (a trial with `p j = 1` counts as having infinite odds), is
optimal among all stopping times for the natural filtration of the success indicators.

## Main results

* `TauCeti.stoppedValue_lastSuccessReward_hittingBtwn`: pointwise, the rule from trial `k < n`
  stops on the last success exactly when there is exactly one success among trials
  `k, …, n - 1`.
* `TauCeti.integral_stoppedValue_lastSuccessReward_hittingBtwn`: if the success events of trials
  `k, …, n - 1` are independent and null-measurable with probabilities `p`, the rule from trial
  `k < n` collects the reward with expectation `oneSuccessProb p k n`.

## References

* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391, Theorem 1 and
  its proof, for the winning probability of the rule from a fixed index and the odds theorem.
* P. C. Allaart and J. A. Islas, *A sharp lower bound for choosing the maximum of an independent
  sequence*, arXiv:1511.02211v2 (2016), Theorem 2.1, for the odds theorem.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Finset

namespace TauCeti

variable {Ω β : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n k : ℕ} {X : ℕ → Ω → β}
  {S : Set β} {p : ℕ → ℝ}

open Classical in
/-- The rule that stops on the first success from trial `k < n` on, or at trial `n - 1` if there
is none, stops on the last success exactly when there is exactly one success among trials
`k, …, n - 1`. -/
theorem stoppedValue_lastSuccessReward_hittingBtwn (hk : k < n) (ω : Ω) :
    stoppedValue (lastSuccessReward n fun j ↦ {ω | X j ω ∈ S})
        (fun ω ↦ ((Function.hittingBtwn (X · ω) S k (n - 1) : ℕ) : WithTop ℕ)) ω =
      {ω | #{j ∈ Finset.Ico k n | X j ω ∈ S} = 1}.indicator 1 ω := by
  rw [stoppedValue_of_eq (ω := ω) (Nat.cast_withTop (Function.hittingBtwn (X · ω) S k (n - 1))),
    lastSuccessReward_def]
  set h := Function.hittingBtwn (X · ω) S k (n - 1)
  obtain ⟨hkh, hhn⟩ : k ≤ h ∧ h ≤ n - 1 := Function.hittingBtwn_mem_Icc (by omega)
  by_cases hex : ∃ j ∈ Set.Icc k (n - 1), X j ω ∈ S
  · -- The rule stops at the first success `h` from `k` on.
    have hhI : X h ω ∈ S := Function.hittingBtwn_mem hex
    have hhmem : h ∈ ({j ∈ Finset.Ico k n | X j ω ∈ S} : Finset ℕ) :=
      Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hkh, by omega⟩, hhI⟩
    -- It wins exactly when the first success from `k` on is the only one.
    have hiff : (h < n ∧ X h ω ∈ S ∧ ∀ j ∈ Finset.Ioo h n, X j ω ∉ S) ↔
        #{j ∈ Finset.Ico k n | X j ω ∈ S} = 1 := by
      rw [Finset.card_eq_one_iff_existsUnique]
      constructor
      · rintro ⟨-, -, hafter⟩
        refine ⟨h, hhmem, fun j hj ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        rcases lt_trichotomy j h with hjh | rfl | hhj
        · exact absurd hj.2 (Function.notMem_of_lt_hittingBtwn (f := (X · ω)) hj.1.1 hjh)
        · rfl
        · exact absurd hj.2 (hafter j (Finset.mem_Ioo.2 ⟨hhj, hj.1.2⟩))
      · intro hunique
        refine ⟨by omega, hhI, fun j hj hjI ↦ (Finset.mem_Ioo.1 hj).1.ne' (hunique.unique
          (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hkh.trans (Finset.mem_Ioo.1 hj).1.le,
            (Finset.mem_Ioo.1 hj).2⟩, hjI⟩) hhmem)⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
  · -- There is no success from `k` on: the rule stops at `n - 1` and loses.
    have hh' : h = n - 1 := Function.hittingBtwn_eq_end_iff.mpr fun hex' ↦ (hex hex').elim
    have hnone (j : ℕ) (hj : j ∈ Finset.Ico k n) : X j ω ∉ S := by
      simp only [Finset.mem_Ico] at hj
      exact fun hjI ↦ hex ⟨j, ⟨hj.1, by omega⟩, hjI⟩
    have hlast : X (n - 1) ω ∉ S := hnone (n - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hcard : #{j ∈ Finset.Ico k n | X j ω ∈ S} = 0 := Finset.card_filter_eq_zero_iff.2 hnone
    simp [hh', hlast, hcard]

/-- **The winning probability of the rule from a fixed trial.** Let `k < n`, and let the success
events `{X j ∈ S}` of trials `k, …, n - 1` be independent and null-measurable, with probabilities
`p j`. The rule that stops on the first success from trial `k` on, or at trial `n - 1` if there is
none, stops on the last success with probability `oneSuccessProb p k n`, the probability of
exactly one success among trials `k, …, n - 1`.

See Bruss, *Sum the odds to one and stop*, Theorem 1 and its proof. -/
theorem integral_stoppedValue_lastSuccessReward_hittingBtwn
    (hindep : iIndepSet (fun j : Finset.Ico k n ↦ {ω | X j ω ∈ S}) μ)
    (hX : ∀ j ∈ Finset.Ico k n, NullMeasurableSet {ω | X j ω ∈ S} μ)
    (hp : ∀ j ∈ Finset.Ico k n, p j = μ.real {ω | X j ω ∈ S}) (hk : k < n) :
    μ[stoppedValue (lastSuccessReward n fun j ↦ {ω | X j ω ∈ S})
        fun ω ↦ ((Function.hittingBtwn (X · ω) S k (n - 1) : ℕ) : WithTop ℕ)] =
      oneSuccessProb p k n := by
  have := hindep.isProbabilityMeasure
  classical
  have hmeas : NullMeasurableSet {ω | #{j ∈ Finset.Ico k n | X j ω ∈ S} = 1} μ := by
    simpa only [Set.preimage_singleton, Set.mem_ofPred_eq] using
      (hindep.hasLaw_card_filter_finset_mem hX).aemeasurable.nullMeasurableSet_preimage
        (measurableSet_singleton 1)
  rw [funext (stoppedValue_lastSuccessReward_hittingBtwn hk), integral_indicator₀ hmeas]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  exact hindep.measureReal_card_filter_eq_one_eq_oneSuccessProb hX hp

end TauCeti
