/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Process.StoppedValue

/-!
# Stopping on the last success

A gambler watches trials `0, …, n - 1` one at a time, trial `i` being a success when the
observation `I i` equals `1`, and wins by stopping on the last success. The reward for stopping at
`i` is `TauCeti.lastSuccessReward n I i`, the indicator that trial `i < n` is a success and no
later trial before `n` is.

For independent trials with success probabilities `p a, …, p (n - 1)`, the probability of exactly
one success among trials `a, …, n - 1` is `TauCeti.oneSuccessProb p a n`, the sum over `k` of
`p k` times the product of `1 - p j` over the other trials `j`. It obeys the recursion
`oneSuccessProb p a n = (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ (1 - p j)`, the product
over `a < j < n`, according to whether trial `a` fails or is the only success.

The rule that stops on the first success from a fixed trial `k < n` on, or at the last trial
`n - 1` if there is none, wins exactly when there is exactly one success among trials
`k, …, n - 1`. So its expected reward is `oneSuccessProb p k n`. Bruss's odds theorem says that one
of these rules, started at a threshold determined by the odds `p j / (1 - p j)`, is optimal among
all stopping rules.

## Main definitions

* `TauCeti.lastSuccessReward n I`: the indicator that trial `i < n` is the last success before `n`.
* `TauCeti.oneSuccessProb p a n`: the probability of exactly one success among independent trials
  `a, …, n - 1` with success probabilities `p`.

## Main results

* `TauCeti.oneSuccessProb_of_lt`: the recursion for `oneSuccessProb` in its first trial.
* `TauCeti.measureReal_card_filter_eq_one_eq_oneSuccessProb`: for independent trials,
  `oneSuccessProb p a n` is the probability of exactly one success among trials `a, …, n - 1`.
* `TauCeti.integral_stoppedValue_lastSuccessReward_hittingBtwn`: the rule that stops on the first
  success from trial `k < n` on collects the reward `lastSuccessReward n I` with expectation
  `oneSuccessProb p k n`.

## References

* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391.
* P. C. Allaart and J. A. Islas, *A sharp lower bound for choosing the maximum of an independent
  sequence*, arXiv:1511.02211v2 (2016), Theorem 2.1 and its proof, for the winning probability of
  the rule from a fixed index.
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
theorem lastSuccessReward_of_le {i : ℕ} (h : n ≤ i) : lastSuccessReward n I i = 0 := by
  ext ω
  simp [lastSuccessReward_def, Nat.not_lt.2 h]

/-- The probability of exactly one success as a sum over the trials. -/
theorem oneSuccessProb_def (p : ℕ → ℝ) (a n : ℕ) :
    oneSuccessProb p a n =
      ∑ k ∈ Finset.Ico a n, p k * ∏ j ∈ (Finset.Ico a n).erase k, (1 - p j) :=
  (rfl)

/-- With no trials there is no success. -/
theorem oneSuccessProb_of_le {a : ℕ} (h : n ≤ a) : oneSuccessProb p a n = 0 := by
  simp [oneSuccessProb_def, Finset.Ico_eq_empty_of_le h]

/-- An empty range of trials has no success. -/
@[simp]
theorem oneSuccessProb_self (p : ℕ → ℝ) (n : ℕ) : oneSuccessProb p n n = 0 :=
  oneSuccessProb_of_le le_rfl

/-- **The recursion for the probability of exactly one success.** Among trials `a, …, n - 1` there
is exactly one success when trial `a` fails and exactly one of the later trials succeeds, or when
trial `a` succeeds and all later trials fail. -/
theorem oneSuccessProb_of_lt {a : ℕ} (h : a < n) :
    oneSuccessProb p a n =
      (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ j ∈ Finset.Ico (a + 1) n, (1 - p j) := by
  have hnotMem : a ∉ Finset.Ico (a + 1) n := by simp
  rw [oneSuccessProb_def, ← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.sum_insert hnotMem,
    Finset.erase_insert hnotMem, oneSuccessProb_def, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hka : k ≠ a := by
    rintro rfl
    exact hnotMem hk
  rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp)]
  ring

/-- For independent trials, the number of successes among trials `a, …, n - 1` has the
Poisson-binomial law of their success probabilities. -/
private theorem hasLaw_card_filter_Ico [IsProbabilityMeasure μ]
    (hI : ∀ i < n, AEMeasurable (I i) μ) (hindep : iIndepFun (fun i : Fin n ↦ I i) μ) (a : ℕ) :
    HasLaw (fun ω ↦ #{j ∈ Finset.Ico a n | I j ω = 1})
      (TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Ico a n ↦
        ⟨μ.real {ω | I j ω = 1}, measureReal_nonneg, measureReal_le_one⟩) μ := by
  -- Restrict the independent family to the trials `a, …, n - 1`.
  have hjn (j : Finset.Ico a n) : (j : ℕ) < n := (Finset.mem_Ico.1 j.property).2
  have hindep' : iIndepFun (fun j : Finset.Ico a n ↦ I j) μ :=
    hindep.precomp (g := fun j ↦ ⟨j, hjn j⟩) fun j l hjl ↦ Subtype.ext (Fin.mk.inj hjl)
  have hlaw := hindep'.hasLaw_card_filter_mem (fun j ↦ hasLaw_map (hI j (hjn j)))
    (s := fun _ ↦ {1}) fun _ ↦ measurableSet_singleton 1
  have hq : (fun j : Finset.Ico a n ↦ (⟨((μ.map (I j)).real {1} : ℝ), by simp⟩ : unitInterval)) =
      fun j ↦ ⟨μ.real {ω | I j ω = 1}, measureReal_nonneg, measureReal_le_one⟩ := by
    ext j
    simp [map_measureReal_apply_of_aemeasurable (hI j (hjn j)) (measurableSet_singleton 1),
      Set.preimage]
  rw [hq] at hlaw
  refine hlaw.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Set.mem_singleton_iff, Finset.univ_eq_attach]
  rw [Finset.filter_attach (fun j ↦ I j ω = 1), Finset.card_map, Finset.card_attach]

/-- **The probability of exactly one success.** For independent trials `I 0, …, I (n - 1)` with
success probabilities `p i = P(I i = 1)`, `oneSuccessProb p a n` is the probability of exactly
one success among trials `a, …, n - 1`. -/
theorem measureReal_card_filter_eq_one_eq_oneSuccessProb (hI : ∀ i < n, AEMeasurable (I i) μ)
    (hindep : iIndepFun (fun i : Fin n ↦ I i) μ) (hp : ∀ i < n, p i = μ.real {ω | I i ω = 1})
    (a : ℕ) :
    μ.real {ω | #{j ∈ Finset.Ico a n | I j ω = 1} = 1} = oneSuccessProb p a n := by
  have := hindep.isProbabilityMeasure
  have hjn (j : Finset.Ico a n) : (j : ℕ) < n := (Finset.mem_Ico.1 j.property).2
  rw [(hasLaw_card_filter_Ico hI hindep a).measureReal_eq (p := (· = 1)) .of_discrete]
  -- The mass at `1` of the Poisson-binomial law, written over the trials `a, …, n - 1`.
  rw [Set.ofPred_eq_eq_singleton,
    TauCeti.Probability.poissonBinomialMeasure_real_singleton_one, Finset.univ_eq_attach,
    oneSuccessProb_def,
    ← Finset.sum_attach (Finset.Ico a n) fun j ↦ p j * ∏ l ∈ (Finset.Ico a n).erase j, (1 - p l)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_erase_attach (fun l ↦ 1 - μ.real {ω | I l ω = 1}) j, hp j (hjn j)]
  refine congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
  rw [hp l (Finset.mem_Ico.1 (Finset.mem_of_mem_erase hl)).2]

/-- The rule that stops on the first success from trial `k < n` on, or at trial `n - 1` if there
is none, stops on the last success exactly when there is exactly one success among trials
`k, …, n - 1`. -/
private theorem stoppedValue_lastSuccessReward_hittingBtwn (hk : k < n) (ω : Ω) :
    stoppedValue (lastSuccessReward n I)
        (fun ω ↦ ((Function.hittingBtwn (I · ω) {1} k (n - 1) : ℕ) : WithTop ℕ)) ω =
      {ω | #{j ∈ Finset.Ico k n | I j ω = 1} = 1}.indicator 1 ω := by
  rw [stoppedValue_of_eq (ω := ω) (Nat.cast_withTop (Function.hittingBtwn (I · ω) {1} k (n - 1))),
    lastSuccessReward_def]
  set h := Function.hittingBtwn (I · ω) {1} k (n - 1) with hh
  by_cases hex : ∃ j ∈ Set.Icc k (n - 1), I j ω ∈ ({1} : Set ℝ)
  · -- The rule stops at the first success `h` from `k` on.
    have hhI : I h ω = 1 := Function.hittingBtwn_mem hex
    have hhn : h < n := by
      have := Function.hittingBtwn_le (I · ω) {1} k (n - 1)
      omega
    have hkh : k ≤ h := Function.start_le_hittingBtwn_of_exists hex
    have hbefore (j : ℕ) (hkj : k ≤ j) (hjh : j < h) : I j ω ≠ 1 :=
      Function.notMem_of_lt_hittingBtwn hkj hjh
    -- It wins exactly when the first success from `k` on is the only one.
    have hiff : (h < n ∧ I h ω = 1 ∧ ∀ j ∈ Finset.Ioo h n, I j ω ≠ 1) ↔
        #{j ∈ Finset.Ico k n | I j ω = 1} = 1 := by
      have hhmem : h ∈ ({j ∈ Finset.Ico k n | I j ω = 1} : Finset ℕ) := by
        simp [hkh, hhn, hhI]
      rw [Finset.card_eq_one]
      constructor
      · rintro ⟨-, -, hafter⟩
        refine ⟨h, Finset.eq_singleton_iff_unique_mem.2 ⟨hhmem, fun j hj ↦ ?_⟩⟩
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        rcases lt_trichotomy j h with hjh | rfl | hhj
        · exact absurd hj.2 (hbefore j hj.1.1 hjh)
        · rfl
        · exact absurd hj.2 (hafter j (Finset.mem_Ioo.2 ⟨hhj, hj.1.2⟩))
      · rintro ⟨b, hb⟩
        refine ⟨hhn, hhI, fun j hj hjI ↦ ?_⟩
        have hjmem : j ∈ ({j ∈ Finset.Ico k n | I j ω = 1} : Finset ℕ) := by
          simp only [Finset.mem_Ioo] at hj
          simp [hjI, hj.2, (hkh.trans hj.1.le)]
        rw [hb, Finset.mem_singleton] at hjmem hhmem
        exact (Finset.mem_Ioo.1 hj).1.ne (hhmem.trans hjmem.symm)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
  · -- There is no success from `k` on: the rule stops at `n - 1` and loses.
    have hh' : h = n - 1 := by
      simp only [hh, Function.hittingBtwn, hex, ↓reduceIte]
    have hnone (j : ℕ) (hj : j ∈ Finset.Ico k n) : I j ω ≠ 1 := by
      simp only [Finset.mem_Ico] at hj
      exact fun hjI ↦ hex ⟨j, ⟨hj.1, by omega⟩, hjI⟩
    have hlast : I (n - 1) ω ≠ 1 := hnone (n - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hcard : #{j ∈ Finset.Ico k n | I j ω = 1} = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 hnone)
    simp [hh', hlast, hcard]

/-- **The winning probability of the rule from a fixed trial.** Let `I 0, …, I (n - 1)` be
independent almost everywhere measurable observations with success probabilities
`p i = P(I i = 1)`, and let `k < n`. The rule that stops on the first success from trial `k` on,
or at trial `n - 1` if there is none, stops on the last success with probability
`oneSuccessProb p k n`, the probability of exactly one success among trials `k, …, n - 1`.

See Allaart and Islas, *A sharp lower bound for choosing the maximum of an independent sequence*,
Theorem 2.1 and its proof. -/
theorem integral_stoppedValue_lastSuccessReward_hittingBtwn (hI : ∀ i < n, AEMeasurable (I i) μ)
    (hindep : iIndepFun (fun i : Fin n ↦ I i) μ) (hp : ∀ i < n, p i = μ.real {ω | I i ω = 1})
    (hk : k < n) :
    μ[stoppedValue (lastSuccessReward n I)
        fun ω ↦ ((Function.hittingBtwn (I · ω) {1} k (n - 1) : ℕ) : WithTop ℕ)] =
      oneSuccessProb p k n := by
  have := hindep.isProbabilityMeasure
  have hmeas : NullMeasurableSet {ω | #{j ∈ Finset.Ico k n | I j ω = 1} = 1} μ :=
    (hasLaw_card_filter_Ico hI hindep k).aemeasurable.nullMeasurableSet_preimage
      (measurableSet_singleton 1)
  rw [funext (stoppedValue_lastSuccessReward_hittingBtwn hk), integral_indicator₀ hmeas]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  exact measureReal_card_filter_eq_one_eq_oneSuccessProb hI hindep hp k

end TauCeti
