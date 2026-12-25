/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.OptimalStopping.SnellEnvelope
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.StoppedValue

/-!
# Optimality of the first meeting time of the Snell envelope and the reward

Let `U` be the Snell envelope of a reward process `Z` with horizon `N` for a filtration `𝓕`
(`TauCeti.snellEnvelope`). The *first meeting time from `n`* is the first time `k ∈ [n, N]` at
which the envelope equals the reward, `U k = Z k`; it exists for `n ≤ N` because `U N = Z N`, and
it is defined as `N` for `n > N`. This file shows that it solves the finite-horizon optimal
stopping problem: it is a stopping time, and its conditional expected reward given `𝓕 n` equals
`U n`, the upper bound of `TauCeti.condExp_stoppedValue_le_snellEnvelope` for every stopping time
with values in `[n, N]`. Integrating at `n = 0`, the mean of `U 0` is the largest expected reward of
a stopping time bounded by `N`: it is the value of the stopping problem.

## Main definitions

* `TauCeti.optimalStoppingTime μ 𝓕 Z N n`: the first time `k ∈ [n, N]` at which the Snell envelope
  equals the reward, a `Function.hittingBtwn` time.

## Main results

* `TauCeti.isStoppingTime_optimalStoppingTime`: if `Z k` is `𝓕 k`-strongly measurable for every
  `k ≤ N`, the first meeting time is a stopping time.
* `TauCeti.condExp_stoppedValue_optimalStoppingTime`: if moreover `Z k` is integrable for every
  `k ≤ N` and `𝓕` is σ-finite for `μ`, the conditional expectation given `𝓕 n` of the reward at the
  first meeting time from `n` is almost everywhere the Snell envelope at `n`.
* `TauCeti.isGreatest_integral_stoppedValue`: under the same hypotheses, the mean of the Snell
  envelope at time `0` is the greatest expected reward over stopping times bounded by `N`.
* `TauCeti.integral_stoppedValue_eq_integral_snellEnvelope`: a sufficient condition for a given
  stopping time bounded by `N` to be optimal: it stops where the reward equals the envelope, and
  before it stops the envelope equals its conditional expectation one step later.

## References

* N. H. Bingham, *M3A22 Mathematical Finance*, Lecture 13, Imperial College London (2016), §7,
  the Proposition on p. 2 and the Theorems on p. 3 (on a finite sample space).
* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, equation (1), p. 2.1, and
  Chapter 3, §3.2, equation (11) and Theorem 3, p. 3.6.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℕ m0}
  {Z : ℕ → Ω → ℝ} {N n : ℕ}

/-- The first meeting time from `n` of the Snell envelope and the reward with horizon `N`: the
least `k ∈ [n, N]` with `snellEnvelope μ 𝓕 Z N k = Z k`, and `N` if there is none, which happens
only when `N < n`. -/
noncomputable def optimalStoppingTime (μ : Measure Ω) (𝓕 : Filtration ℕ m0) (Z : ℕ → Ω → ℝ)
    (N n : ℕ) : Ω → WithTop ℕ :=
  fun ω ↦ (Function.hittingBtwn (fun k ↦ snellEnvelope μ 𝓕 Z N k ω - Z k ω) {0} n N : ℕ)

/-- The first meeting time unfolded as a hitting time. -/
theorem optimalStoppingTime_apply (ω : Ω) :
    optimalStoppingTime μ 𝓕 Z N n ω =
      (Function.hittingBtwn (fun k ↦ snellEnvelope μ 𝓕 Z N k ω - Z k ω) {0} n N : ℕ) :=
  (rfl)

/-- The value of a process at the first meeting time is its value at the underlying hitting
time. -/
private theorem stoppedValue_optimalStoppingTime_apply {β : Type*} (u : ℕ → Ω → β) (ω : Ω) :
    stoppedValue u (optimalStoppingTime μ 𝓕 Z N n) ω =
      u (Function.hittingBtwn (fun k ↦ snellEnvelope μ 𝓕 Z N k ω - Z k ω) {0} n N) ω :=
  stoppedValue_of_eq ((optimalStoppingTime_apply ω).trans (Nat.cast_withTop _))

/-- The first meeting time is at most the horizon. -/
theorem optimalStoppingTime_le (ω : Ω) : optimalStoppingTime μ 𝓕 Z N n ω ≤ N := by
  rw [optimalStoppingTime_apply, Nat.cast_le]
  exact Function.hittingBtwn_le _ _ _ _

/-- Up to the horizon, the first meeting time from `n` is at least `n`. -/
theorem le_optimalStoppingTime (hn : n ≤ N) (ω : Ω) :
    (n : WithTop ℕ) ≤ optimalStoppingTime μ 𝓕 Z N n ω := by
  rw [optimalStoppingTime_apply, Nat.cast_le]
  exact Function.start_le_hittingBtwn hn

/-- From the horizon on, the first meeting time is the horizon. -/
theorem optimalStoppingTime_of_le (h : N ≤ n) :
    optimalStoppingTime μ 𝓕 Z N n = fun _ ↦ (N : WithTop ℕ) := by
  funext ω
  rw [optimalStoppingTime_apply, Function.hittingBtwn_of_le h]

/-- Up to the horizon, the first meeting time from `n` is `n` at a point where the Snell envelope
at `n` equals the reward. -/
theorem optimalStoppingTime_apply_of_eq (hn : n ≤ N) {ω : Ω}
    (hω : snellEnvelope μ 𝓕 Z N n ω = Z n ω) : optimalStoppingTime μ 𝓕 Z N n ω = n := by
  rw [optimalStoppingTime_apply, Nat.cast_inj]
  exact le_antisymm (Function.hittingBtwn_le_of_mem' le_rfl hn (by simp [hω]))
    (Function.start_le_hittingBtwn hn)

/-- At a point where the Snell envelope at `n` differs from the reward, the first meeting time from
`n` is the first meeting time from `n + 1`. -/
theorem optimalStoppingTime_apply_of_ne {ω : Ω} (hω : snellEnvelope μ 𝓕 Z N n ω ≠ Z n ω) :
    optimalStoppingTime μ 𝓕 Z N n ω = optimalStoppingTime μ 𝓕 Z N (n + 1) ω := by
  rw [optimalStoppingTime_apply, optimalStoppingTime_apply,
    hittingBtwn_succ_of_notMem (u := fun k ω ↦ snellEnvelope μ 𝓕 Z N k ω - Z k ω) (ω := ω)
      (by simpa [sub_eq_zero] using hω)]

/-- The Snell envelope equals the reward at the first meeting time. -/
theorem stoppedValue_snellEnvelope_optimalStoppingTime :
    stoppedValue (snellEnvelope μ 𝓕 Z N) (optimalStoppingTime μ 𝓕 Z N n) =
      stoppedValue Z (optimalStoppingTime μ 𝓕 Z N n) := by
  funext ω
  rcases lt_or_ge N n with hNn | hn
  · rw [stoppedValue_optimalStoppingTime_apply, stoppedValue_optimalStoppingTime_apply,
      Function.hittingBtwn_of_le hNn.le, snellEnvelope_self]
  have hmem := Function.hittingBtwn_mem (f := fun k ↦ snellEnvelope μ 𝓕 Z N k ω - Z k ω)
    (A := {0}) ⟨N, ⟨hn, le_rfl⟩, by simp⟩
  rw [stoppedValue_optimalStoppingTime_apply, stoppedValue_optimalStoppingTime_apply]
  simpa [sub_eq_zero] using hmem

/-- Before the first meeting time from `n`, the Snell envelope differs from the reward. -/
theorem snellEnvelope_apply_ne_of_lt_optimalStoppingTime {k : ℕ} {ω : Ω} (hnk : n ≤ k)
    (hk : (k : WithTop ℕ) < optimalStoppingTime μ 𝓕 Z N n ω) :
    snellEnvelope μ 𝓕 Z N k ω ≠ Z k ω := by
  rw [optimalStoppingTime_apply, Nat.cast_lt] at hk
  simpa [sub_eq_zero] using Function.notMem_of_lt_hittingBtwn hnk hk

/-- **The first meeting time is a stopping time.** If `Z k` is `𝓕 k`-strongly measurable for every
`k` up to the horizon, the first meeting time of the Snell envelope and the reward from any time
`n` is a stopping time. -/
theorem isStoppingTime_optimalStoppingTime (hZ : ∀ k ≤ N, StronglyMeasurable[𝓕 k] (Z k))
    (n : ℕ) : IsStoppingTime 𝓕 (optimalStoppingTime μ 𝓕 Z N n) := by
  intro i
  -- The stopping-time condition is stated with the coercion `WithTop.some`; use `Nat.cast`.
  rw [← Nat.cast_withTop]
  rcases lt_or_ge i N with hi | hi
  · have hset : {ω | optimalStoppingTime μ 𝓕 Z N n ω ≤ i} =
        ⋃ j ∈ Set.Icc n i, {ω | snellEnvelope μ 𝓕 Z N j ω = Z j ω} := by
      ext ω
      simp [optimalStoppingTime_apply, Function.hittingBtwn_le_iff_of_lt hi, sub_eq_zero]
    rw [hset]
    exact MeasurableSet.biUnion (Set.to_countable _) fun j hj ↦ 𝓕.mono hj.2 _
      ((stronglyAdapted_snellEnvelope hZ j).measurableSet_eq_fun (hZ j (hj.2.trans hi.le)))
  · have hset : {ω | optimalStoppingTime μ 𝓕 Z N n ω ≤ i} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (optimalStoppingTime_le ω).trans (mod_cast hi)
    rw [hset]
    exact MeasurableSet.univ

/-- Before the horizon, the reward at the first meeting time from `n` is the reward at `n` where
the Snell envelope at `n` equals the reward, and the reward at the first meeting time from `n + 1`
elsewhere. -/
private theorem stoppedValue_optimalStoppingTime_of_lt (h : n < N) :
    stoppedValue Z (optimalStoppingTime μ 𝓕 Z N n) =
      {ω | snellEnvelope μ 𝓕 Z N n ω = Z n ω}.indicator (Z n) +
        {ω | snellEnvelope μ 𝓕 Z N n ω = Z n ω}ᶜ.indicator
          (stoppedValue Z (optimalStoppingTime μ 𝓕 Z N (n + 1))) := by
  funext ω
  by_cases hω : snellEnvelope μ 𝓕 Z N n ω = Z n ω
  · simp [hω, stoppedValue_of_eq ((optimalStoppingTime_apply_of_eq h.le hω).trans
      (Nat.cast_withTop n))]
  · simp [hω, stoppedValue, optimalStoppingTime_apply_of_ne hω]

variable [SigmaFiniteFiltration μ 𝓕]

/-- From the horizon on, the conditional expected reward at the first meeting time is the Snell
envelope, both being the reward at the horizon. -/
private theorem condExp_stoppedValue_optimalStoppingTime_of_le
    (hZ : ∀ k ≤ N, StronglyMeasurable[𝓕 k] (Z k)) (hint : ∀ k ≤ N, Integrable (Z k) μ)
    (h : N ≤ n) :
    μ[stoppedValue Z (optimalStoppingTime μ 𝓕 Z N n) | 𝓕 n] = snellEnvelope μ 𝓕 Z N n := by
  have hval : stoppedValue Z (optimalStoppingTime μ 𝓕 Z N n) = Z N := funext fun ω ↦ by
    rw [stoppedValue_optimalStoppingTime_apply, Function.hittingBtwn_of_le h]
  rw [hval, snellEnvelope_of_le h,
    condExp_of_stronglyMeasurable (𝓕.le n) ((hZ N le_rfl).mono (𝓕.mono h)) (hint N le_rfl)]

/-- **Optimality of the first meeting time.** If `Z k` is `𝓕 k`-strongly measurable and
integrable for every `k` up to the horizon and `𝓕` is σ-finite for `μ`, the conditional
expectation given `𝓕 n` of the reward at the first meeting time from `n` is almost everywhere the
Snell envelope at `n`. By `TauCeti.condExp_stoppedValue_le_snellEnvelope`, no stopping time with
values in `[n, N]` does better.

See Bingham, *M3A22 Mathematical Finance*, Lecture 13, §7, and Ferguson, *Optimal Stopping and
Applications*, §3.2, Theorem 3. -/
theorem condExp_stoppedValue_optimalStoppingTime (hZ : ∀ k ≤ N, StronglyMeasurable[𝓕 k] (Z k))
    (hint : ∀ k ≤ N, Integrable (Z k) μ) (n : ℕ) :
    μ[stoppedValue Z (optimalStoppingTime μ 𝓕 Z N n) | 𝓕 n] =ᵐ[μ] snellEnvelope μ 𝓕 Z N n := by
  rcases le_or_gt N n with hNn | hnN
  · exact (condExp_stoppedValue_optimalStoppingTime_of_le hZ hint hNn).eventuallyEq
  -- Backward induction from the horizon.
  refine Nat.decreasingInduction (motive := fun k _ ↦
      μ[stoppedValue Z (optimalStoppingTime μ 𝓕 Z N k) | 𝓕 k] =ᵐ[μ] snellEnvelope μ 𝓕 Z N k)
    (fun k hk ih ↦ ?_) (condExp_stoppedValue_optimalStoppingTime_of_le hZ hint le_rfl).eventuallyEq
    hnN.le
  -- On the event `A` where the envelope meets the reward at `k`, the reward at the first meeting
  -- time is `Z k`; off `A` it is the reward at the first meeting time from `k + 1`.
  set A := {ω | snellEnvelope μ 𝓕 Z N k ω = Z k ω}
  set X := stoppedValue Z (optimalStoppingTime μ 𝓕 Z N (k + 1))
  have hA : MeasurableSet[𝓕 k] A :=
    (stronglyAdapted_snellEnvelope hZ k).measurableSet_eq_fun (hZ k hk.le)
  have hX : Integrable X μ :=
    (isStoppingTime_optimalStoppingTime hZ (k + 1)).integrable_stoppedValue_of_ae_le hint
      (ae_of_all _ optimalStoppingTime_le)
  have hsum : μ[A.indicator (Z k) + Aᶜ.indicator X | 𝓕 k] =ᵐ[μ]
      μ[A.indicator (Z k) | 𝓕 k] + μ[Aᶜ.indicator X | 𝓕 k] :=
    condExp_add ((hint k hk.le).indicator (𝓕.le k _ hA)) (hX.indicator (𝓕.le k _ hA.compl)) _
  have hmeet : μ[A.indicator (Z k) | 𝓕 k] = A.indicator (Z k) :=
    condExp_of_stronglyMeasurable (𝓕.le k) ((hZ k hk.le).indicator hA)
      ((hint k hk.le).indicator (𝓕.le k _ hA))
  have hcont : μ[Aᶜ.indicator X | 𝓕 k] =ᵐ[μ] Aᶜ.indicator (μ[X | 𝓕 k]) :=
    condExp_indicator hX hA.compl
  -- The tower property and the induction hypothesis identify the continuation value.
  have htower : μ[X | 𝓕 k] =ᵐ[μ] μ[snellEnvelope μ 𝓕 Z N (k + 1) | 𝓕 k] :=
    (condExp_condExp_of_le (𝓕.mono k.le_succ) (𝓕.le (k + 1))).symm.trans (condExp_congr_ae ih)
  rw [stoppedValue_optimalStoppingTime_of_lt hk]
  filter_upwards [hsum, hcont, htower] with ω hsumω hcontω htowerω
  rw [hsumω, Pi.add_apply, hmeet, hcontω]
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω), add_zero]
    exact hω.symm
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω), zero_add, htowerω]
    exact (snellEnvelope_apply_eq_condExp_of_ne hk hω).symm

/-- **The value of the optimal stopping problem.** If `Z k` is `𝓕 k`-strongly measurable and
integrable for every `k` up to the horizon and `𝓕` is σ-finite for `μ`, the mean of the Snell
envelope at time `0` is the greatest expected reward `∫ ω, stoppedValue Z τ ω ∂μ` over stopping
times `τ` bounded by `N`. It is attained by the first meeting time
`optimalStoppingTime μ 𝓕 Z N 0`.

See Bingham, *M3A22 Mathematical Finance*, Lecture 13, §7, and Ferguson, *Optimal Stopping and
Applications*, Chapter 2, equation (1). -/
theorem isGreatest_integral_stoppedValue (hZ : ∀ k ≤ N, StronglyMeasurable[𝓕 k] (Z k))
    (hint : ∀ k ≤ N, Integrable (Z k) μ) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime 𝓕 τ ∧ (∀ ω, τ ω ≤ N) ∧
      ∫ ω, stoppedValue Z τ ω ∂μ = x} (∫ ω, snellEnvelope μ 𝓕 Z N 0 ω ∂μ) := by
  refine ⟨⟨optimalStoppingTime μ 𝓕 Z N 0, isStoppingTime_optimalStoppingTime hZ 0,
    optimalStoppingTime_le, ?_⟩, ?_⟩
  · rw [← integral_condExp (𝓕.le 0)]
    exact integral_congr_ae (condExp_stoppedValue_optimalStoppingTime hZ hint 0)
  · rintro _ ⟨τ, hτ, hτN, rfl⟩
    rw [← integral_condExp (𝓕.le 0)]
    exact integral_mono_ae integrable_condExp (integrable_snellEnvelope hint 0)
      (condExp_stoppedValue_le_snellEnvelope hZ hint hτ (ae_of_all _ fun ω ↦ by simp)
        (ae_of_all _ hτN))

/-- **A criterion for optimality.** A stopping time `τ` bounded by `N` has the greatest expected
reward, the mean of the Snell envelope at time `0`, if the reward at `τ` equals the envelope at `τ`
and, before `τ`, the envelope equals its conditional expectation one step later. -/
theorem integral_stoppedValue_eq_integral_snellEnvelope
    (hint : ∀ k ≤ N, Integrable (Z k) μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ) (hτN : ∀ ω, τ ω ≤ N)
    (hstop : stoppedValue Z τ =ᵐ[μ] stoppedValue (snellEnvelope μ 𝓕 Z N) τ)
    (hcont : ∀ k < N, ∀ᵐ ω ∂μ, (k : WithTop ℕ) < τ ω →
      snellEnvelope μ 𝓕 Z N k ω = μ[snellEnvelope μ 𝓕 Z N (k + 1) | 𝓕 k] ω) :
    ∫ ω, stoppedValue Z τ ω ∂μ = ∫ ω, snellEnvelope μ 𝓕 Z N 0 ω ∂μ := by
  set U := snellEnvelope μ 𝓕 Z N
  have hU (k : ℕ) : Integrable (U k) μ := integrable_snellEnvelope hint k
  have hUτ : Integrable (stoppedValue U τ) μ :=
    hτ.integrable_stoppedValue_of_ae_le (fun k _ ↦ hU k) (ae_of_all _ hτN)
  have hset (k : ℕ) : {ω | ((0 : ℕ) : WithTop ℕ) ≤ k ∧ (k : WithTop ℕ) < τ ω} =
      {ω | (k : WithTop ℕ) < τ ω} := by
    ext ω; simp
  have hmeas (k : ℕ) : MeasurableSet[𝓕 k] {ω | (k : WithTop ℕ) < τ ω} := hτ.measurableSet_gt k
  have hsum := stoppedValue_sub_eq_sum' (u := U) (τ := fun _ ↦ ((0 : ℕ) : WithTop ℕ)) (π := τ)
    (fun ω ↦ by simp) hτN
  have h0 : stoppedValue U (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) = U 0 :=
    funext fun ω ↦ stoppedValue_of_eq (Nat.cast_withTop 0)
  rw [h0] at hsum
  rw [integral_congr_ae hstop, ← sub_eq_zero, ← integral_sub hUτ (hU 0)]
  refine (integral_congr_ae (ae_of_all _ (congrFun hsum))).trans ?_
  simp only [hset, Finset.sum_apply]
  rw [integral_finsetSum _ fun k _ ↦
    ((hU (k + 1)).sub (hU k)).indicator (𝓕.le k _ (hmeas k))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_indicator (𝓕.le k _ (hmeas k))]
  simp only [Pi.sub_apply]
  rw [integral_sub (hU _).integrableOn (hU _).integrableOn, sub_eq_zero,
    ← setIntegral_condExp (𝓕.le k) (hU (k + 1)) (hmeas k)]
  rcases lt_or_ge k N with hk | hk
  · refine setIntegral_congr_ae (𝓕.le k _ (hmeas k)) ?_
    filter_upwards [hcont k hk] with ω hω hωτ using (hω hωτ).symm
  · have : {ω | (k : WithTop ℕ) < τ ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
      absurd (hω.trans_le (hτN ω)) (not_lt.2 (mod_cast hk))
    simp [this]

end TauCeti
