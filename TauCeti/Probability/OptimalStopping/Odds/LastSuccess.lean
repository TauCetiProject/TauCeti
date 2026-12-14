/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Process.StoppedValue

/-!
# Stopping on the last success

A gambler watches trials `0, …, n - 1` one at a time, trial `i` being a success when the
observation `I i` equals `1`, and wins by stopping on the last success. The reward for stopping at
`i` is `TauCeti.lastSuccessReward n I i`, the indicator that trial `i < n` is a success and no
later trial before `n` is.

For success probabilities `p a, …, p (n - 1)`, `TauCeti.oneSuccessProb p a n` is the sum over `k`
of `p k` times the product of `1 - p j` over the other trials `j`. When the success events
`{I j = 1}`, `a ≤ j < n`, are independent and null-measurable with probabilities `p j`, it is the
probability of exactly one success among trials `a, …, n - 1`. For `a < n` it obeys the recursion
`oneSuccessProb p a n = (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ (1 - p j)`, the product
over `a < j < n`, according to whether trial `a` fails or is the only success.

The rule that stops on the first success from a fixed trial `k < n` on, or at the last trial
`n - 1` if there is none, wins exactly when there is exactly one success among trials
`k, …, n - 1`. So, under the same independence and null-measurability conditions on the success
events `{I j = 1}`, `k ≤ j < n`, its expected reward is `oneSuccessProb p k n`. Bruss's odds
theorem says that one of these rules, started at a threshold determined by the odds
`p j / (1 - p j)` (a trial with `p j = 1` counts as having infinite odds), is optimal among all
stopping times for the natural filtration of the observations.

## Main definitions

* `TauCeti.lastSuccessReward n I`: the indicator that trial `i < n` is the last success before `n`.
* `TauCeti.oneSuccessProb p a n`: the probability of exactly one success among independent trials
  `a, …, n - 1` with success probabilities `p`.

## Main results

* `TauCeti.integrable_lastSuccessReward`: each reward is integrable for a finite measure when the
  observations before the horizon are almost everywhere measurable.
* `TauCeti.oneSuccessProb_of_lt`: for `a < n`, the recursion for `oneSuccessProb` in its first
  trial.
* `TauCeti.measureReal_card_filter_eq_one_eq_oneSuccessProb`: if the success events of trials
  `a, …, n - 1` are independent and null-measurable with probabilities `p`, then
  `oneSuccessProb p a n` is the probability of exactly one success among them.
* `TauCeti.integral_stoppedValue_lastSuccessReward_hittingBtwn`: under the same conditions on
  trials `k, …, n - 1`, the rule that stops on the first success from trial `k < n` on collects
  the reward `lastSuccessReward n I` with expectation `oneSuccessProb p k n`.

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

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n k : ℕ} {I : ℕ → Ω → ℝ}
  {p : ℕ → ℝ}

/-- The reward for stopping on the last success: the indicator that `i < n`, trial `i` is a
success (`I i = 1`) and no later trial before `n` is. It is `0` for `i ≥ n`. -/
noncomputable def lastSuccessReward (n : ℕ) (I : ℕ → Ω → ℝ) (i : ℕ) : Ω → ℝ :=
  {ω | i < n ∧ I i ω = 1 ∧ ∀ j ∈ Finset.Ioo i n, I j ω ≠ 1}.indicator 1

/-- The probability of exactly one success among independent trials `a, …, n - 1` with success
probabilities `p a, …, p (n - 1)`: the sum over `k` of `p k` times the product of `1 - p j` over
the other trials `j`. It is `0` when `n ≤ a`. -/
def oneSuccessProb (p : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico a n, p k * ∏ j ∈ (Finset.Ico a n).erase k, (1 - p j)

/-- The reward for stopping on the last success as an indicator. -/
theorem lastSuccessReward_def (n : ℕ) (I : ℕ → Ω → ℝ) (i : ℕ) :
    lastSuccessReward n I i =
      {ω | i < n ∧ I i ω = 1 ∧ ∀ j ∈ Finset.Ioo i n, I j ω ≠ 1}.indicator 1 :=
  (rfl)

/-- There is no reward for stopping after the last trial. -/
@[simp]
theorem lastSuccessReward_of_le {i : ℕ} (h : n ≤ i) : lastSuccessReward n I i = 0 := by
  ext ω
  simp [lastSuccessReward_def, Nat.not_lt.2 h]

/-- Before the horizon, the reward is the indicator that trial `i` succeeds and every later trial
before `n` fails. -/
theorem lastSuccessReward_of_lt {i : ℕ} (h : i < n) :
    lastSuccessReward n I i =
      ({ω | I i ω = 1} ∩ ⋂ j ∈ Finset.Ioo i n, {ω | I j ω = 1}ᶜ).indicator 1 := by
  rw [lastSuccessReward_def]
  congr 1
  ext ω
  simp [h]

/-- Each reward is measurable when the observations before the horizon are. -/
theorem measurable_lastSuccessReward (hI : ∀ j < n, Measurable (I j)) (i : ℕ) :
    Measurable (lastSuccessReward n I i) := by
  rcases lt_or_ge i n with hi | hi
  · rw [lastSuccessReward_of_lt hi]
    exact measurable_one.indicator ((hI i hi (measurableSet_singleton 1)).inter
      (Finset.measurableSet_biInter _ fun j hj ↦
        (hI j (Finset.mem_Ioo.1 hj).2 (measurableSet_singleton 1)).compl))
  · rw [lastSuccessReward_of_le hi]
    exact measurable_zero

/-- Each reward is almost everywhere measurable when the observations before the horizon are. -/
theorem aemeasurable_lastSuccessReward (hI : ∀ j < n, AEMeasurable (I j) μ) (i : ℕ) :
    AEMeasurable (lastSuccessReward n I i) μ := by
  rcases lt_or_ge i n with hi | hi
  · rw [lastSuccessReward_of_lt hi]
    exact measurable_one.aemeasurable.indicator₀
      (((hI i hi).nullMeasurableSet_preimage (measurableSet_singleton 1)).inter
        (Finset.nullMeasurableSet_biInter _ fun j hj ↦
          ((hI j (Finset.mem_Ioo.1 hj).2).nullMeasurableSet_preimage
            (measurableSet_singleton 1)).compl))
  · rw [lastSuccessReward_of_le hi]
    exact aemeasurable_zero

/-- Each reward is integrable for a finite measure when the observations before the horizon are
almost everywhere measurable. -/
theorem integrable_lastSuccessReward [IsFiniteMeasure μ] (hI : ∀ j < n, AEMeasurable (I j) μ)
    (i : ℕ) : Integrable (lastSuccessReward n I i) μ :=
  .of_bound (aemeasurable_lastSuccessReward hI i).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ ω).trans (by simp))

/-- The probability of exactly one success as a sum over the trials. -/
theorem oneSuccessProb_def (p : ℕ → ℝ) (a n : ℕ) :
    oneSuccessProb p a n =
      ∑ k ∈ Finset.Ico a n, p k * ∏ j ∈ (Finset.Ico a n).erase k, (1 - p j) :=
  (rfl)

/-- With no trials there is no success. -/
@[simp]
theorem oneSuccessProb_of_le {a : ℕ} (h : n ≤ a) : oneSuccessProb p a n = 0 := by
  simp [oneSuccessProb_def, Finset.Ico_eq_empty_of_le h]

/-- An empty range of trials has no success. -/
theorem oneSuccessProb_self (p : ℕ → ℝ) (n : ℕ) : oneSuccessProb p n n = 0 :=
  oneSuccessProb_of_le le_rfl

/-- A single trial has exactly one success with its success probability. -/
@[simp]
theorem oneSuccessProb_self_add_one (p : ℕ → ℝ) (a : ℕ) : oneSuccessProb p a (a + 1) = p a := by
  simp [oneSuccessProb_def]

/-- **The recursion for the probability of exactly one success.** For `a < n`, among trials
`a, …, n - 1` there is exactly one success when trial `a` fails and exactly one of the later
trials succeeds, or when trial `a` succeeds and all later trials fail. -/
theorem oneSuccessProb_of_lt {a : ℕ} (h : a < n) :
    oneSuccessProb p a n =
      (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ j ∈ Finset.Ico (a + 1) n, (1 - p j) := by
  have hnotMem : a ∉ Finset.Ico (a + 1) n := by simp
  calc oneSuccessProb p a n
      = p a * ∏ j ∈ Finset.Ico (a + 1) n, (1 - p j) +
          ∑ k ∈ Finset.Ico (a + 1) n, p k * ∏ j ∈ insert a ((Finset.Ico (a + 1) n).erase k),
            (1 - p j) := by
        -- Split off the first trial `a`.
        rw [oneSuccessProb_def, ← Finset.insert_Ico_add_one_left_eq_Ico h,
          Finset.sum_insert hnotMem, Finset.erase_insert hnotMem]
        refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
        rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hk hnotMem).symm]
    _ = (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ j ∈ Finset.Ico (a + 1) n, (1 - p j) := by
        -- Factor `1 - p a` out of the later terms.
        rw [oneSuccessProb_def, Finset.mul_sum, add_comm]
        refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [Finset.prod_insert (by simp)]
        ring

/-- **The probability of exactly one success.** If the success events `{I j = 1}` of trials
`a, …, n - 1` are independent and null-measurable, with probabilities `p j`, then
`oneSuccessProb p a n` is the probability of exactly one success among these trials. -/
theorem measureReal_card_filter_eq_one_eq_oneSuccessProb {a : ℕ}
    (hindep : iIndepSet (fun j : Finset.Ico a n ↦ {ω | I j ω = 1}) μ)
    (hI : ∀ j ∈ Finset.Ico a n, NullMeasurableSet {ω | I j ω = 1} μ)
    (hp : ∀ j ∈ Finset.Ico a n, p j = μ.real {ω | I j ω = 1}) :
    μ.real {ω | #{j ∈ Finset.Ico a n | I j ω = 1} = 1} = oneSuccessProb p a n := by
  have hlaw : HasLaw (fun ω ↦ #{j ∈ Finset.Ico a n | I j ω = 1}) _ μ :=
    hindep.hasLaw_card_filter_finset_mem hI
  calc μ.real {ω | #{j ∈ Finset.Ico a n | I j ω = 1} = 1}
      = ∑ j ∈ (Finset.Ico a n).attach, μ.real {ω | I j ω = 1} *
          ∏ l ∈ (Finset.Ico a n).attach.erase j, (1 - μ.real {ω | I l ω = 1}) := by
        -- The mass at `1` of the Poisson-binomial law of the count.
        rw [hlaw.measureReal_eq (p := (· = 1)) .of_discrete, Set.ofPred_eq_eq_singleton,
          TauCeti.Probability.poissonBinomialMeasure_real_singleton_one, Finset.univ_eq_attach]
    _ = ∑ j ∈ (Finset.Ico a n).attach, p j * ∏ l ∈ (Finset.Ico a n).erase j, (1 - p l) := by
        -- Reindex the products over the trials `a, …, n - 1` and insert `p`.
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.prod_erase_attach (fun l ↦ 1 - μ.real {ω | I l ω = 1}) j, hp j j.property]
        exact congrArg _
          (Finset.prod_congr rfl fun l hl ↦ by rw [hp l (Finset.mem_of_mem_erase hl)])
    _ = oneSuccessProb p a n :=
        Finset.sum_attach _ fun j ↦ p j * ∏ l ∈ (Finset.Ico a n).erase j, (1 - p l)

/-- The rule that stops on the first success from trial `k < n` on, or at trial `n - 1` if there
is none, stops on the last success exactly when there is exactly one success among trials
`k, …, n - 1`. -/
private theorem stoppedValue_lastSuccessReward_hittingBtwn (hk : k < n) (ω : Ω) :
    stoppedValue (lastSuccessReward n I)
        (fun ω ↦ ((Function.hittingBtwn (I · ω) {1} k (n - 1) : ℕ) : WithTop ℕ)) ω =
      {ω | #{j ∈ Finset.Ico k n | I j ω = 1} = 1}.indicator 1 ω := by
  rw [stoppedValue_of_eq (ω := ω) (Nat.cast_withTop (Function.hittingBtwn (I · ω) {1} k (n - 1))),
    lastSuccessReward_def]
  set h := Function.hittingBtwn (I · ω) {1} k (n - 1)
  obtain ⟨hkh, hhn⟩ : k ≤ h ∧ h ≤ n - 1 := Function.hittingBtwn_mem_Icc (by omega)
  by_cases hex : ∃ j ∈ Set.Icc k (n - 1), I j ω ∈ ({1} : Set ℝ)
  · -- The rule stops at the first success `h` from `k` on.
    have hhI : I h ω = 1 := Function.hittingBtwn_mem hex
    have hhmem : h ∈ ({j ∈ Finset.Ico k n | I j ω = 1} : Finset ℕ) :=
      Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hkh, by omega⟩, hhI⟩
    -- It wins exactly when the first success from `k` on is the only one.
    have hiff : (h < n ∧ I h ω = 1 ∧ ∀ j ∈ Finset.Ioo h n, I j ω ≠ 1) ↔
        #{j ∈ Finset.Ico k n | I j ω = 1} = 1 := by
      rw [Finset.card_eq_one_iff_existsUnique]
      constructor
      · rintro ⟨-, -, hafter⟩
        refine ⟨h, hhmem, fun j hj ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        rcases lt_trichotomy j h with hjh | rfl | hhj
        · exact absurd hj.2 (Function.notMem_of_lt_hittingBtwn hj.1.1 hjh)
        · rfl
        · exact absurd hj.2 (hafter j (Finset.mem_Ioo.2 ⟨hhj, hj.1.2⟩))
      · intro hunique
        refine ⟨by omega, hhI, fun j hj hjI ↦ (Finset.mem_Ioo.1 hj).1.ne' (hunique.unique
          (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hkh.trans (Finset.mem_Ioo.1 hj).1.le,
            (Finset.mem_Ioo.1 hj).2⟩, hjI⟩) hhmem)⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
  · -- There is no success from `k` on: the rule stops at `n - 1` and loses.
    have hh' : h = n - 1 := Function.hittingBtwn_eq_end_iff.mpr fun hex' ↦ (hex hex').elim
    have hnone (j : ℕ) (hj : j ∈ Finset.Ico k n) : ¬I j ω = 1 := by
      simp only [Finset.mem_Ico] at hj
      exact fun hjI ↦ hex ⟨j, ⟨hj.1, by omega⟩, hjI⟩
    have hlast : I (n - 1) ω ≠ 1 := hnone (n - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hcard : #{j ∈ Finset.Ico k n | I j ω = 1} = 0 := Finset.card_filter_eq_zero_iff.2 hnone
    simp [hh', hlast, hcard]

/-- **The winning probability of the rule from a fixed trial.** Let `k < n`, and let the success
events `{I j = 1}` of trials `k, …, n - 1` be independent and null-measurable, with probabilities
`p j`. The rule that stops on the first success from trial `k` on, or at trial `n - 1` if there is
none, stops on the last success with probability `oneSuccessProb p k n`, the probability of
exactly one success among trials `k, …, n - 1`.

See Bruss, *Sum the odds to one and stop*, Theorem 1 and its proof. -/
theorem integral_stoppedValue_lastSuccessReward_hittingBtwn
    (hindep : iIndepSet (fun j : Finset.Ico k n ↦ {ω | I j ω = 1}) μ)
    (hI : ∀ j ∈ Finset.Ico k n, NullMeasurableSet {ω | I j ω = 1} μ)
    (hp : ∀ j ∈ Finset.Ico k n, p j = μ.real {ω | I j ω = 1}) (hk : k < n) :
    μ[stoppedValue (lastSuccessReward n I)
        fun ω ↦ ((Function.hittingBtwn (I · ω) {1} k (n - 1) : ℕ) : WithTop ℕ)] =
      oneSuccessProb p k n := by
  have := hindep.isProbabilityMeasure
  have hmeas : NullMeasurableSet {ω | #{j ∈ Finset.Ico k n | I j ω = 1} = 1} μ :=
    (hindep.hasLaw_card_filter_finset_mem hI).aemeasurable.nullMeasurableSet_preimage
      (measurableSet_singleton 1)
  rw [funext (stoppedValue_lastSuccessReward_hittingBtwn hk), integral_indicator₀ hmeas]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  exact measureReal_card_filter_eq_one_eq_oneSuccessProb hindep hI hp

end TauCeti
