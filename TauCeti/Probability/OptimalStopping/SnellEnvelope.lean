/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OptionalSampling

/-!
# The Snell envelope of a finite-horizon reward

Let `𝓕` be a filtration indexed by `ℕ` on a measure space, `Z : ℕ → Ω → ℝ` a reward
process and `N : ℕ` a horizon. The *Snell envelope* `U` of `Z` with horizon `N` is defined by
backward induction: `U n = Z N` for `n ≥ N` and, for `n < N`,
`U n = max (Z n) (μ[U (n + 1) | 𝓕 n])`.
In optimal stopping, `U n` is the best conditional expected reward, given the information at time
`n`, of a stopping time taking values in `[n, N]`. This file sets up the recursion and proves the
structural characterization on which that optimality rests: the envelope is the least
supermartingale dominating the reward up to the horizon. Conditional optional sampling then gives
an upper bound for the expected reward of every admissible stopping time.

## Main definitions

* `TauCeti.snellEnvelope μ 𝓕 Z N`: the Snell envelope of `Z` with horizon `N`.

## Main results

* `TauCeti.le_snellEnvelope`: the envelope dominates the reward up to the horizon.
* `TauCeti.supermartingale_snellEnvelope`: if `Z n` is `𝓕 n`-strongly measurable and integrable
  for every `n ≤ N` and `𝓕` is σ-finite for `μ`, the envelope is a supermartingale.
* `TauCeti.snellEnvelope_le_of_supermartingale`: if `Z n` is integrable for every `n ≤ N`, every
  supermartingale dominating `Z` almost everywhere up to the horizon dominates the envelope almost
  everywhere up to the horizon. Together with the two previous results, the envelope is the least
  supermartingale dominating the reward up to the horizon.
* `MeasureTheory.Integrable.snellEnvelope_ae_eq_condExp_of_le_condExp`: if the reward lies below
  the conditional expectation of its terminal value up to the horizon, the envelope is that
  conditional
  expectation, so stopping at the horizon is optimal.
* `TauCeti.condExp_stoppedValue_le_snellEnvelope`: under the supermartingale hypotheses, the
  conditional expectation of the reward at a stopping time almost surely in `[n, N]`, given
  `𝓕 n`, is bounded above by the envelope at `n`, by
  `MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le`.

The envelope is extended beyond the horizon by the constant process `Z N`, so that it is a process
indexed by all of `ℕ`, as Mathlib's supermartingales are.

## References

* N. H. Bingham, *M3A22 Mathematical Finance*, Lecture 13, Imperial College London (2016), §7,
  the Theorem on p. 2 (on a finite sample space).
* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 3, §3.2, Theorem 2, p. 3.5.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℕ m0}
  {Z : ℕ → Ω → ℝ} {N n : ℕ}

/-- The Snell envelope of the reward process `Z` with horizon `N`, defined by backward induction:
it is `Z N` at every time `n ≥ N`, and at a time `n < N` it is the pointwise maximum of the reward
`Z n` and the conditional expectation given `𝓕 n` of the envelope at time `n + 1`. -/
noncomputable def snellEnvelope (μ : Measure Ω) (𝓕 : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (N : ℕ)
    (n : ℕ) : Ω → ℝ :=
  if n < N then Z n ⊔ μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] else Z N
termination_by N - n

/-- Before the horizon, the Snell envelope is the maximum of the reward and the conditional
expectation of the envelope one step later. -/
theorem snellEnvelope_of_lt (h : n < N) :
    snellEnvelope μ 𝓕 Z N n = Z n ⊔ μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] := by
  rw [snellEnvelope, ite_eq_left h]

/-- The pointwise form of `TauCeti.snellEnvelope_of_lt`. -/
theorem snellEnvelope_apply_of_lt (h : n < N) (ω : Ω) :
    snellEnvelope μ 𝓕 Z N n ω = max (Z n ω) (μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] ω) := by
  rw [snellEnvelope_of_lt h, Pi.sup_apply]

/-- From the horizon on, the Snell envelope is the reward at the horizon. -/
theorem snellEnvelope_of_le (h : N ≤ n) : snellEnvelope μ 𝓕 Z N n = Z N := by
  rw [snellEnvelope, ite_eq_right h.not_gt]

/-- At the horizon, the Snell envelope is the reward. -/
@[simp]
theorem snellEnvelope_self : snellEnvelope μ 𝓕 Z N N = Z N :=
  snellEnvelope_of_le le_rfl

/-- The Snell envelope dominates the reward up to the horizon. -/
theorem le_snellEnvelope (h : n ≤ N) : Z n ≤ snellEnvelope μ 𝓕 Z N n := by
  rcases h.lt_or_eq with h | rfl
  · rw [snellEnvelope_of_lt h]
    exact le_sup_left
  · rw [snellEnvelope_self]

/-- Before the horizon, the Snell envelope dominates the conditional expectation of its next
value. -/
theorem condExp_snellEnvelope_succ_le (h : n < N) :
    μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] ≤ snellEnvelope μ 𝓕 Z N n := by
  rw [snellEnvelope_of_lt h (n := n)]
  exact le_sup_right

/-- Before the horizon, at a point where the Snell envelope differs from the reward, it equals the
conditional expectation of its next value. -/
theorem snellEnvelope_apply_eq_condExp_of_ne (h : n < N) {ω : Ω}
    (hω : snellEnvelope μ 𝓕 Z N n ω ≠ Z n ω) :
    snellEnvelope μ 𝓕 Z N n ω = μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] ω := by
  rw [snellEnvelope_apply_of_lt h] at hω ⊢
  exact (max_choice _ _).resolve_left hω

/-- The Snell envelope of a reward that is integrable up to the horizon is integrable at every
time. -/
theorem integrable_snellEnvelope (hint : ∀ n ≤ N, Integrable (Z n) μ) (n : ℕ) :
    Integrable (snellEnvelope μ 𝓕 Z N n) μ := by
  rcases le_or_gt N n with h | h
  · rw [snellEnvelope_of_le h]
    exact hint N le_rfl
  · refine Nat.decreasingInduction
      (motive := fun k _ => Integrable (snellEnvelope μ 𝓕 Z N k) μ) (fun k hk _ => ?_) ?_ h.le
    · rw [snellEnvelope_of_lt hk]
      exact (hint k hk.le).sup integrable_condExp
    · simpa using hint N le_rfl

/-- The Snell envelope of a reward `Z` with `Z n` strongly measurable for `𝓕 n` for every `n` up
to the horizon is strongly adapted to `𝓕`. -/
theorem stronglyAdapted_snellEnvelope (hZ : ∀ n ≤ N, StronglyMeasurable[𝓕 n] (Z n)) :
    StronglyAdapted 𝓕 (snellEnvelope μ 𝓕 Z N) := by
  intro n
  rcases lt_or_ge n N with h | h
  · rw [snellEnvelope_of_lt h]
    exact ((hZ n h.le).measurable.sup stronglyMeasurable_condExp.measurable).stronglyMeasurable
  · rw [snellEnvelope_of_le h]
    exact (hZ N le_rfl).mono (𝓕.mono h)

/-- **The Snell envelope is a supermartingale.** If `Z n` is `𝓕 n`-strongly measurable and
integrable for every `n` up to the horizon and `𝓕` is σ-finite for `μ`, the Snell envelope of `Z`
is a supermartingale. -/
theorem supermartingale_snellEnvelope [SigmaFiniteFiltration μ 𝓕]
    (hZ : ∀ n ≤ N, StronglyMeasurable[𝓕 n] (Z n)) (hint : ∀ n ≤ N, Integrable (Z n) μ) :
    Supermartingale (snellEnvelope μ 𝓕 Z N) 𝓕 μ := by
  let U := snellEnvelope μ 𝓕 Z N
  have hadp : StronglyAdapted 𝓕 U := stronglyAdapted_snellEnvelope hZ
  have hU (k : ℕ) : Integrable (U k) μ := integrable_snellEnvelope hint k
  have hsucc (k : ℕ) : μ[U (k + 1) | 𝓕 k] ≤ᵐ[μ] U k := by
    rcases lt_or_ge k N with h | h
    · exact ae_of_all _ (condExp_snellEnvelope_succ_le h)
    · have hnow : U k = Z N := snellEnvelope_of_le h
      have hnext : U (k + 1) = Z N := snellEnvelope_of_le (h.trans k.le_succ)
      rw [hnow, hnext,
        condExp_of_stronglyMeasurable (𝓕.le k) ((hZ N le_rfl).mono (𝓕.mono h)) (hint N le_rfl)]
  exact supermartingale_nat_of_condExp_succ_le hadp hU hsucc

/-- **Minimality of the Snell envelope.** If `Z n` is integrable for every `n` up to the horizon,
every supermartingale that dominates `Z` almost everywhere up to the horizon dominates the Snell
envelope of `Z` almost everywhere up to the horizon. -/
theorem snellEnvelope_le_of_supermartingale {V : ℕ → Ω → ℝ}
    (hint : ∀ n ≤ N, Integrable (Z n) μ) (hV : Supermartingale V 𝓕 μ)
    (hZV : ∀ n ≤ N, Z n ≤ᵐ[μ] V n) (hn : n ≤ N) :
    snellEnvelope μ 𝓕 Z N n ≤ᵐ[μ] V n := by
  refine Nat.decreasingInduction (motive := fun k _ => snellEnvelope μ 𝓕 Z N k ≤ᵐ[μ] V k)
    (fun k hk ih => ?_) ?_ hn
  · have hcond : μ[snellEnvelope μ 𝓕 Z N (k + 1) | 𝓕 k] ≤ᵐ[μ] V k :=
      (condExp_mono (integrable_snellEnvelope hint _) (hV.integrable _) ih).trans
        (hV.condExp_ae_le k.le_succ)
    filter_upwards [hZV k hk.le, hcond] with ω hZω hcondω
    rw [snellEnvelope_of_lt hk]
    exact sup_le hZω hcondω
  · simpa using hZV N le_rfl

/-- For a stopping time `τ` taking values almost surely in `[n, N]`, the conditional expected
stopped reward given `𝓕 n` is almost surely at most the Snell envelope at `n`. The reward is assumed
strongly adapted and integrable up to `N`, and the filtration is σ-finite for `μ`.
See Bingham, *M3A22 Mathematical Finance*, Lecture 13, §7. -/
theorem condExp_stoppedValue_le_snellEnvelope [SigmaFiniteFiltration μ 𝓕]
    (hZ : ∀ k ≤ N, StronglyMeasurable[𝓕 k] (Z k)) (hint : ∀ k ≤ N, Integrable (Z k) μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ)
    (hn : ∀ᵐ ω ∂μ, (n : WithTop ℕ) ≤ τ ω) (hN : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) :
    μ[stoppedValue Z τ | 𝓕 n] ≤ᵐ[μ] snellEnvelope μ 𝓕 Z N n := by
  let U := snellEnvelope μ 𝓕 Z N
  have hU : Supermartingale U 𝓕 μ := supermartingale_snellEnvelope hZ hint
  have hsample : μ[stoppedValue U τ | 𝓕 n] ≤ᵐ[μ] U n :=
    hU.condExp_stoppedValue_ae_le hτ hn hN
  have hreward : Integrable (stoppedValue Z τ) μ := hτ.integrable_stoppedValue_of_ae_le hint hN
  have hle : stoppedValue Z τ ≤ᵐ[μ] stoppedValue U τ := by
    filter_upwards [hN] with ω hω using le_snellEnvelope (WithTop.untopA_le hω) ω
  have henv : Integrable (stoppedValue U τ) μ :=
    hτ.integrable_stoppedValue_of_ae_le (fun k _ ↦ hU.integrable k) hN
  exact (condExp_mono hreward henv hle).trans hsample

/-- If the reward lies below the conditional expectation of its terminal value at every date up
to the horizon, the envelope is that conditional expectation up to the horizon. -/
theorem _root_.MeasureTheory.Integrable.snellEnvelope_ae_eq_condExp_of_le_condExp
    [SigmaFiniteFiltration μ 𝓕]
    (hint : Integrable (Z N) μ)
    (h : ∀ n ≤ N, Z n ≤ᵐ[μ] μ[Z N | 𝓕 n]) :
    ∀ n ≤ N, snellEnvelope μ 𝓕 Z N n =ᵐ[μ] μ[Z N | 𝓕 n] := by
  suffices H : ∀ k n, n + k = N → snellEnvelope μ 𝓕 Z N n =ᵐ[μ] μ[Z N | 𝓕 n] from
    fun n hn ↦ H (N - n) n (by omega)
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = N := by omega
    -- At the horizon the reward lies below its conditional expectation and has the same mean.
    rw [snellEnvelope_self]
    exact (integral_eq_iff_of_ae_le hint integrable_condExp (h n le_rfl)).1
      (integral_condExp (𝓕.le n)).symm
  | succ k ih =>
    intro n hn
    have hnN : n < N := by omega
    have htower : μ[snellEnvelope μ 𝓕 Z N (n + 1) | 𝓕 n] =ᵐ[μ] μ[Z N | 𝓕 n] :=
      (condExp_congr_ae (ih (n + 1) (by omega))).trans
        (condExp_condExp_of_le (𝓕.mono (Nat.le_succ n)) (𝓕.le (n + 1)))
    filter_upwards [htower, h n hnN.le] with ω h1 h2
    rw [snellEnvelope_apply_of_lt hnN, h1]
    exact max_eq_right h2

end TauCeti
