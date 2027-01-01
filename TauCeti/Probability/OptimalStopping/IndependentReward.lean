/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.OptimalStopping.Optimality
import Mathlib.Probability.ConditionalExpectation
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

## Main results

* `TauCeti.snellEnvelope_ae_eq_max_of_indep`: the Snell envelope at time `n` is `max (Z n) (w n)`.
* `TauCeti.condExp_snellEnvelope_succ_ae_eq_of_indep`: for `n < N` the conditional expectation of
  the envelope at time `n + 1` given `𝓕 n` is the constant `w n`.
* `TauCeti.isGreatest_integral_stoppedValue_of_indep`: the greatest expected reward is
  `E[max (Z 0) (w 0)]`.
* `TauCeti.integral_stoppedValue_eq_of_indep`: a stopping time that stops only where `w k ≤ Z k` and
  passes over `k` only where `Z k ≤ w k` attains it.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, pp. 2.1–2.2: backward
  induction, and its form for the secretary problem, where the rewards are independent.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} {w : ℕ → ℝ} {N n : ℕ}

/-- The conditional expectation of `max (Z (n + 1)) (w (n + 1))` given `𝓕 n` is the constant
`w n`. -/
private theorem condExp_ae_eq_of_ae_eq_max (hZ : ∀ k ≤ N, Measurable (Z k))
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k) (hn : n < N) {V : Ω → ℝ}
    (hV : V =ᵐ[μ] fun ω ↦ max (Z (n + 1) ω) (w (n + 1))) : μ[V | 𝓕 n] =ᵐ[μ] fun _ ↦ w n := by
  refine (condExp_congr_ae hV).trans ?_
  rw [← hw n hn]
  exact condExp_indep_eq (hZ (n + 1) hn).comap_le (𝓕.le n)
    ((comap_measurable _).max measurable_const).stronglyMeasurable (hind n hn)

/-- **The Snell envelope of independent rewards.** If `Z (k + 1)` is independent of `𝓕 k` for every
`k < N`, and the numbers `w k` satisfy the backward recursion `w k = E[max (Z (k + 1)) (w (k + 1))]`
with `w N ≤ Z N` almost surely, then the Snell envelope at `n ≤ N` is `max (Z n) (w n)`. For `n < N`
the number `w n` is the value of continuing after time `n`. -/
theorem snellEnvelope_ae_eq_max_of_indep (hZ : ∀ k ≤ N, Measurable (Z k))
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    (hwN : ∀ᵐ ω ∂μ, w N ≤ Z N ω) (hn : n ≤ N) :
    snellEnvelope μ 𝓕 Z N n =ᵐ[μ] fun ω ↦ max (Z n ω) (w n) := by
  refine Nat.decreasingInduction
    (motive := fun k _ ↦ snellEnvelope μ 𝓕 Z N k =ᵐ[μ] fun ω ↦ max (Z k ω) (w k))
    (fun k hk ih ↦ ?_) ?_ hn
  · filter_upwards [condExp_ae_eq_of_ae_eq_max hZ hind hw hk ih] with ω hω
    rw [snellEnvelope_apply_of_lt hk, hω]
  · filter_upwards [hwN] with ω hω
    rw [snellEnvelope_self, max_eq_left hω]

/-- **The continuation value of independent rewards.** Under the hypotheses of
`TauCeti.snellEnvelope_ae_eq_max_of_indep`, the conditional expectation given `𝓕 n` of the Snell
envelope at time `n + 1 ≤ N` is almost surely the constant `w n`. -/
theorem condExp_snellEnvelope_succ_ae_eq_of_indep (hZ : ∀ k ≤ N, Measurable (Z k))
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    (hwN : ∀ᵐ ω ∂μ, w N ≤ Z N ω) (hn : n < N) :
    μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] =ᵐ[μ] fun _ ↦ w n :=
  condExp_ae_eq_of_ae_eq_max hZ hind hw hn (snellEnvelope_ae_eq_max_of_indep hZ hind hw hwN hn)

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
  rw [← integral_congr_ae (snellEnvelope_ae_eq_max_of_indep
    (fun k hk ↦ (hZ k hk).measurable.mono (𝓕.le k) le_rfl) hind hw hwN (Nat.zero_le N))]
  exact isGreatest_integral_stoppedValue hZ hint

/-- **Optimal rules for independent rewards.** Under the hypotheses of
`TauCeti.isGreatest_integral_stoppedValue_of_indep`, a stopping time bounded by `N` attains the
greatest expected reward if it stops only where the reward is at least the continuation value, and
passes over a time `k < N` only where the reward is at most the continuation value. -/
theorem integral_stoppedValue_eq_of_indep
    (hZ : ∀ k ≤ N, Measurable (Z k)) (hint : ∀ k ≤ N, Integrable (Z k) μ)
    (hind : ∀ k < N, Indep (MeasurableSpace.comap (Z (k + 1)) inferInstance) (𝓕 k) μ)
    (hw : ∀ k < N, ∫ ω, max (Z (k + 1) ω) (w (k + 1)) ∂μ = w k)
    (hwN : ∀ᵐ ω ∂μ, w N ≤ Z N ω)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ) (hτN : ∀ ω, τ ω ≤ N)
    (hstop : ∀ k ≤ N, ∀ᵐ ω ∂μ, τ ω = k → w k ≤ Z k ω)
    (hcont : ∀ k < N, ∀ᵐ ω ∂μ, (k : WithTop ℕ) < τ ω → Z k ω ≤ w k) :
    ∫ ω, stoppedValue Z τ ω ∂μ = ∫ ω, max (Z 0 ω) (w 0) ∂μ := by
  have hU (k : ℕ) (hk : k ≤ N) := snellEnvelope_ae_eq_max_of_indep hZ hind hw hwN hk
  rw [← integral_congr_ae (hU 0 (Nat.zero_le N))]
  refine integral_stoppedValue_eq_integral_snellEnvelope hint hτ hτN ?_ fun k hk ↦ ?_
  · filter_upwards [ae_all_iff.2 fun k ↦ Filter.eventually_imp_distrib_left.2 (hU k),
      ae_all_iff.2 fun k ↦ Filter.eventually_imp_distrib_left.2 (hstop k)] with ω hUω hstopω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) (hτN ω))
    have hkN : k ≤ N := by simpa [← hk, ← Nat.cast_withTop] using hτN ω
    rw [stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm, hUω k hkN,
      max_eq_left (hstopω k hkN (hk.symm.trans (Nat.cast_withTop k).symm))]
  · filter_upwards [hU k hk.le, hcont k hk,
      condExp_snellEnvelope_succ_ae_eq_of_indep hZ hind hw hwN hk] with ω hω hcω hE hωτ
    rw [hω, hE, max_eq_right (hcω hωτ)]

end TauCeti
