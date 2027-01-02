/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.OptimalStopping.Optimality
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Optimal stopping of independent rewards

Let `Z 0, …, Z N` be integrable rewards adapted to a filtration `𝓕` such that `Z (k + 1)` is
independent of `𝓕 k`. The past then gives no information on future rewards, and the backward
recursion for the Snell envelope reduces to a recursion for numbers: the continuation values
`w k = E[max (Z (k + 1)) (w (k + 1))]`. The Snell envelope at time `k` is `max (Z k) (w k)`, and it
is optimal to stop as soon as the reward is at least the continuation value.

The continuation values enter as a hypothesis, a sequence `w` satisfying the recursion for `k < N`
together with `w N ≤ Z N` almost surely. This lets a closed form of `w` be checked directly.

The measure is arbitrary. Under a measure of infinite total mass, integrable independent rewards
vanish almost everywhere after time `0`, and the results on expected rewards are checked directly.

## Main results

* `TauCeti.snellEnvelope_ae_eq_max_of_indep`: the Snell envelope at time `n` is `max (Z n) (w n)`.
* `TauCeti.condExp_snellEnvelope_succ_ae_eq_of_indep`: for `n < N` the conditional expectation of
  the envelope at time `n + 1` given `𝓕 n` is the constant `w n`.
* `TauCeti.isGreatest_integral_stoppedValue_of_indep`: the greatest expected reward is
  `E[max (Z 0) (w 0)]`.
* `TauCeti.integral_stoppedValue_eq_of_indep`: a stopping time that stops only where `w k ≤ Z k` and
  passes over `k` only where `Z k ≤ w k` has this expected reward.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, pp. 2.1–2.2: backward
  induction, and its form for the secretary problem, where the rewards are independent.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℕ m0}
  {Z : ℕ → Ω → ℝ} {w : ℕ → ℝ} {N n : ℕ}

/-- The conditional expectation of `max (Z (n + 1)) (w (n + 1))` given `𝓕 n` is the constant
`w n`. -/
private theorem condExp_ae_eq_of_ae_eq_max
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k) (hn : n < N) {V : Ω → ℝ}
    (hV : V =ᵐ[μ] fun ω ↦ max (Z (n + 1) ω) (w (n + 1))) : μ[V | 𝓕 n] =ᵐ[μ] fun _ ↦ w n := by
  refine (condExp_congr_ae hV).trans ?_
  rw [← hw n hn]
  exact (hind n hn).condExp_ae_eq_integral (𝓕.le n)
    ((comap_measurable _).max measurable_const).aestronglyMeasurable

/-- **The Snell envelope of independent rewards.** If `Z (k + 1)` is independent of `𝓕 k` for every
`k < N`, and the numbers `w k` satisfy the backward recursion `w k = E[max (Z (k + 1)) (w (k + 1))]`
with `w N ≤ Z N` almost surely, then the Snell envelope at `n ≤ N` is `max (Z n) (w n)`. For `n < N`
the number `w n` is the value of continuing after time `n`. -/
theorem snellEnvelope_ae_eq_max_of_indep
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    (hwN : ∀ᵐ ω ∂μ, w N ≤ Z N ω) (hn : n ≤ N) :
    snellEnvelope μ 𝓕 Z N n =ᵐ[μ] fun ω ↦ max (Z n ω) (w n) := by
  refine Nat.decreasingInduction
    (motive := fun k _ ↦ snellEnvelope μ 𝓕 Z N k =ᵐ[μ] fun ω ↦ max (Z k ω) (w k))
    (fun k hk ih ↦ ?_) ?_ hn
  · filter_upwards [condExp_ae_eq_of_ae_eq_max hind hw hk ih] with ω hω
    rw [snellEnvelope_apply_of_lt hk, hω]
  · filter_upwards [hwN] with ω hω
    rw [snellEnvelope_self, max_eq_left hω]

/-- **The continuation value of independent rewards.** Under the hypotheses of
`TauCeti.snellEnvelope_ae_eq_max_of_indep`, the conditional expectation given `𝓕 n` of the Snell
envelope at time `n + 1 ≤ N` is almost surely the constant `w n`. -/
theorem condExp_snellEnvelope_succ_ae_eq_of_indep
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    (hwN : ∀ᵐ ω ∂μ, w N ≤ Z N ω) (hn : n < N) :
    μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] =ᵐ[μ] fun _ ↦ w n :=
  condExp_ae_eq_of_ae_eq_max hind hw hn (snellEnvelope_ae_eq_max_of_indep hind hw hwN hn)

/-- Under a measure of infinite total mass, independent rewards vanish almost everywhere after time
`0`, and the continuation value at time `0 < N` is `0`. So a rule that passes over time `0` earns
`w 0`. -/
private theorem ae_stoppedValue_eq_of_measure_univ_eq_top (hμ : μ Set.univ = ⊤)
    (hint : ∀ k ≤ N, Integrable (Z k) μ)
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    {τ : Ω → WithTop ℕ} (hτN : ∀ ω, τ ω ≤ N) :
    ∀ᵐ ω ∂μ, 0 < τ ω → stoppedValue Z τ ω = w 0 := by
  have hzero (k : ℕ) (hk : k < N) : Z (k + 1) =ᵐ[μ] 0 :=
    (hind k hk).ae_eq_zero_of_measure_univ_eq_top hμ (hint _ hk)
      (comap_measurable _).aestronglyMeasurable
  filter_upwards [ae_all_iff.2 fun k ↦ Filter.eventually_imp_distrib_left.2 (hzero k)]
    with ω hω hτ
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) (hτN ω))
  have hkN : k ≤ N := by simpa [← hk, ← Nat.cast_withTop] using hτN ω
  have hk0 : 0 < k := by simpa [← hk, ← Nat.cast_withTop] using hτ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  have hw0 : w 0 = 0 := by
    have hcongr : (fun ω ↦ max (Z (0 + 1) ω) (w (0 + 1))) =ᵐ[μ] fun _ ↦ max 0 (w (0 + 1)) :=
      (hzero 0 (by omega)).mono fun ω hω ↦ by simp [hω]
    rw [← hw 0 (by omega), integral_congr_ae hcongr]
    simp [measureReal_def, hμ]
  rw [stoppedValue_of_eq hk.symm, hw0]
  exact hω j hkN

/-- Under a measure of infinite total mass, a rule that is optimal at time `0` earns
`max (Z 0) (w 0)` almost everywhere. -/
private theorem stoppedValue_ae_eq_max_of_measure_univ_eq_top (hμ : μ Set.univ = ⊤)
    (hint : ∀ k ≤ N, Integrable (Z k) μ)
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    {τ : Ω → WithTop ℕ} (hτN : ∀ ω, τ ω ≤ N) (hstop : ∀ᵐ ω ∂μ, τ ω = 0 → w 0 ≤ Z 0 ω)
    (hcont : ∀ᵐ ω ∂μ, 0 < τ ω → Z 0 ω ≤ w 0) :
    stoppedValue Z τ =ᵐ[μ] fun ω ↦ max (Z 0 ω) (w 0) := by
  filter_upwards [ae_stoppedValue_eq_of_measure_univ_eq_top hμ hint hind hw hτN, hstop, hcont]
    with ω hω hsω hcω
  rcases eq_zero_or_pos (τ ω) with h0 | h0
  · rw [stoppedValue_of_eq h0, max_eq_left (hsω h0)]
  · rw [hω h0, max_eq_right (hcω h0)]

/-- **The value of stopping independent rewards.** For adapted, integrable rewards with `Z (k + 1)`
independent of `𝓕 k`, and continuation values `w` as in `TauCeti.snellEnvelope_ae_eq_max_of_indep`,
the greatest expected reward over stopping times bounded by `N` is `E[max (Z 0) (w 0)]`. -/
theorem isGreatest_integral_stoppedValue_of_indep
    (hZ : ∀ k ≤ N, StronglyMeasurable[𝓕 k] (Z k)) (hint : ∀ k ≤ N, Integrable (Z k) μ)
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    (hwN : ∀ᵐ ω ∂μ, w N ≤ Z N ω) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime 𝓕 τ ∧ (∀ ω, τ ω ≤ N) ∧
      ∫ ω, stoppedValue Z τ ω ∂μ = x} (∫ ω, max (Z 0 ω) (w 0) ∂μ) := by
  classical
  by_cases hμ : μ Set.univ = ⊤
  swap
  · have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
    rw [← integral_congr_ae (snellEnvelope_ae_eq_max_of_indep hind hw hwN (Nat.zero_le N))]
    exact isGreatest_integral_stoppedValue hZ hint
  -- Under an infinite measure, stop at time `0` where `w 0 ≤ Z 0`, and at the horizon elsewhere.
  let s : Set Ω := {ω | w 0 ≤ Z 0 ω}
  let σ : Ω → WithTop ℕ := s.piecewise (fun _ ↦ (0 : ℕ)) fun _ ↦ (N : ℕ)
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_piecewise_const (Nat.zero_le N)
    (measurableSet_le measurable_const (hZ 0 (Nat.zero_le N)).measurable)
  have hσN (ω : Ω) : σ ω ≤ N := by by_cases hω : ω ∈ s <;> simp [σ, hω]
  have hσmax : stoppedValue Z σ =ᵐ[μ] fun ω ↦ max (Z 0 ω) (w 0) := by
    refine stoppedValue_ae_eq_max_of_measure_univ_eq_top hμ hint hind hw hσN ?_
      (ae_of_all _ fun ω hω ↦ ?_)
    · filter_upwards [hwN] with ω hωN hω
      by_contra hs
      obtain rfl : N = 0 := by simpa [σ, s, hs] using hω
      exact hs hωN
    · by_contra hs
      simp [σ, s, (not_le.1 hs).le] at hω
  refine ⟨⟨σ, hσ, hσN, integral_congr_ae hσmax⟩, ?_⟩
  rintro _ ⟨τ, hτ, hτN, rfl⟩
  refine integral_mono_ae (hτ.integrable_stoppedValue_of_ae_le hint (ae_of_all _ hτN))
    ((hσ.integrable_stoppedValue_of_ae_le hint (ae_of_all _ hσN)).congr hσmax) ?_
  filter_upwards [ae_stoppedValue_eq_of_measure_univ_eq_top hμ hint hind hw hτN] with ω hω
  rcases eq_zero_or_pos (τ ω) with h0 | h0
  · exact (stoppedValue_of_eq h0).trans_le (le_max_left _ _)
  · exact (hω h0).trans_le (le_max_right _ _)

/-- **Optimal rules for independent rewards.** Let `Z` be integrable up to time `N` with `Z (k + 1)`
independent of `𝓕 k`, and let `w k = E[max (Z (k + 1)) (w (k + 1))]` for `k < N`. A stopping time
bounded by `N` has expected reward `E[max (Z 0) (w 0)]` if it stops only where the reward is at
least the continuation value, and passes over a time `k < N` only where the reward is at most the
continuation value. By `TauCeti.isGreatest_integral_stoppedValue_of_indep`, this is the greatest
expected reward if `Z` is adapted and `w N ≤ Z N` almost surely. -/
theorem integral_stoppedValue_eq_of_indep
    (hint : ∀ k ≤ N, Integrable (Z k) μ)
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ) (hτN : ∀ ω, τ ω ≤ N)
    (hstop : ∀ k ≤ N, ∀ᵐ ω ∂μ, τ ω = k → w k ≤ Z k ω)
    (hcont : ∀ k < N, ∀ᵐ ω ∂μ, (k : WithTop ℕ) < τ ω → Z k ω ≤ w k) :
    ∫ ω, stoppedValue Z τ ω ∂μ = ∫ ω, max (Z 0 ω) (w 0) ∂μ := by
  by_cases hμ : μ Set.univ = ⊤
  · refine integral_congr_ae (stoppedValue_ae_eq_max_of_measure_univ_eq_top hμ hint hind hw hτN
      (by simpa using hstop 0 (Nat.zero_le N)) ?_)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ae_of_all _ fun ω hω ↦ absurd (hτN ω) (by simpa using hω.ne')
    · simpa using hcont 0 hN
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
  -- The process `max (Z k) (w k)` agrees with the reward at `τ`, and is a martingale before `τ`.
  let U : ℕ → Ω → ℝ := fun k ω ↦ max (Z k ω) (w k)
  have hU (k : ℕ) (hk : k ≤ N) : Integrable (U k) μ := (hint k hk).sup (integrable_const _)
  have hτU : stoppedValue Z τ =ᵐ[μ] stoppedValue U τ := by
    filter_upwards [ae_all_iff.2 fun k ↦ Filter.eventually_imp_distrib_left.2 (hstop k)] with ω hω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) (hτN ω))
    have hkN : k ≤ N := by simpa [← hk, ← Nat.cast_withTop] using hτN ω
    rw [stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm]
    exact (max_eq_left (hω k hkN (hk.symm.trans (Nat.cast_withTop k).symm))).symm
  rw [integral_congr_ae hτU,
    ← (isStoppingTime_const 𝓕 0).integral_stoppedValue_eq_of_ae_eq_condExp hτ (fun _ ↦ bot_le) hτN
      hU fun k hk ↦ ?_]
  · exact congrArg (integral μ) (stoppedValue_const U 0)
  · filter_upwards [hcont k hk, condExp_ae_eq_of_ae_eq_max hind hw hk .rfl] with ω hω hE _ hωτ
    exact (max_eq_right (hω hωτ)).trans hE.symm

end TauCeti
