/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Secretary.RelativeRanks
public import TauCeti.Probability.OptimalStopping.SnellEnvelope
import TauCeti.Probability.Martingale.OptionalSampling
import TauCeti.Probability.OptimalStopping.IndependentReward

/-!
# Optimal stopping when the value of a candidate depends on its relative rank

In the variants of the secretary problem, `n` candidates arrive in uniformly random order, only
their relative ranks `R 0, …, R (n - 1)` are observed (`TauCeti.IsRelativeRanks`), and stopping at
candidate `i` earns a reward `Y i` which may depend on later arrivals: for instance the indicator
that candidate `i` is the best, the second best, or the worst of all. This file solves these
problems when the conditional expectation of `Y i`, given the relative ranks up to time `i`, is a
function `p i (R i)` of the relative rank of candidate `i` alone.

The relative ranks are independent and `R i` is uniform on `{0, …, i}`. So the rewards `p i (R i)`
are independent, and the problem reduces to the backward recursion for the continuation values
$$w_i = \frac{1}{i + 2} \sum_{r = 0}^{i + 1} \max(p_{i + 1}(r), w_{i + 1}).$$
As in `TauCeti.isGreatest_integral_stoppedValue_of_indep`, the numbers `w` enter through a
hypothesis, so that a closed form can be checked directly.

## Main results

* `TauCeti.IsRelativeRanks.snellEnvelope_ae_eq_max`: the Snell envelope of the rewards `p i (R i)`
  is `max (p i (R i)) (w i)`.
* `TauCeti.IsRelativeRanks.condExp_snellEnvelope_succ_ae_eq`: the conditional expectation of the
  envelope one step later, given the relative ranks up to time `i`, is the constant `w i`.
* `TauCeti.IsRelativeRanks.isGreatest_integral_stoppedValue`: the greatest expected reward over the
  stopping times that stop at one of the `n` candidates is `max (p 0 0) (w 0)`.
* `TauCeti.IsRelativeRanks.integral_stoppedValue_eq`: a rule attains it if it stops only where
  stopping is worth at least the continuation value, and passes over a candidate only where
  stopping is worth at most the continuation value.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, pp. 2.1–2.2: backward
  induction for the secretary problem, where the rewards are independent.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.IsRelativeRanks

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {R : ℕ → Ω → ℕ} {n : ℕ}
  {Y : ℕ → Ω → ℝ} {p : ℕ → ℕ → ℝ} {w : ℕ → ℝ}

/-- The rewards `p i (R i)` are independent, and the results on independent rewards apply to
them. -/
private theorem independentReward (h : IsRelativeRanks μ n R) (hR : ∀ i, Measurable (R i))
    (hn : 0 < n) (hw : ∀ i, i + 1 < n → ((i : ℝ) + 2)⁻¹ * ∑ r ∈ Finset.range (i + 2),
      max (p (i + 1) r) (w (i + 1)) = w i) (hwn : ∀ r < n, w (n - 1) ≤ p (n - 1) r) :
    (∀ k, StronglyMeasurable[rankFiltration R hR k] fun ω ↦ p k (R k ω)) ∧
    (∀ k < n - 1, Indep (MeasurableSpace.comap (fun ω ↦ p (k + 1) (R (k + 1) ω)) inferInstance)
      (rankFiltration R hR k) μ) ∧
    (∀ k < n - 1, ∫ ω, max (p (k + 1) (R (k + 1) ω)) (w (k + 1)) ∂μ = w k) ∧
    (∀ᵐ ω ∂μ, w (n - 1) ≤ p (n - 1) (R (n - 1) ω)) ∧
    ∫ ω, max (p 0 (R 0 ω)) (w 0) ∂μ = max (p 0 0) (w 0) := by
  have hmeas (k : ℕ) : Measurable (p k) := measurable_of_countable _
  refine ⟨fun k ↦ ((hmeas k).comp (measurable_rankFiltration hR le_rfl)).stronglyMeasurable,
    fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
  · refine indep_of_indep_of_le_left (h.indep_comap_rankFiltration hR k.lt_succ_self (by omega)) ?_
    exact ((hmeas (k + 1)).comp (comap_measurable (R (k + 1)))).comap_le
  · rw [h.integral_comp_rank (hR _).aemeasurable (show k + 1 < n by omega)
      (fun r ↦ max (p (k + 1) r) (w (k + 1))), smul_eq_mul, ← hw k (by omega)]
    push_cast
    ring_nf
  · filter_upwards [h.ae_rank_le (hR _).aemeasurable (show n - 1 < n by omega)] with ω hω
    exact hwn _ (by omega)
  · rw [h.integral_comp_rank (hR _).aemeasurable hn (fun r ↦ max (p 0 r) (w 0))]
    simp

/-- **The Snell envelope of rewards that depend on the relative rank.** Let `R` be the relative
ranks of `n ≥ 1` candidates in uniformly random order. If the numbers `w i` satisfy the backward
recursion `w i = (i + 2)⁻¹ * ∑ r ≤ i + 1, max (p (i + 1) r) (w (i + 1))` for `i + 1 < n`, and
`w (n - 1)` is at most every value of `p (n - 1)`, then the Snell envelope of the rewards
`p i (R i)` with horizon `n - 1` is almost surely `max (p i (R i)) (w i)` at every `i ≤ n - 1`. -/
theorem snellEnvelope_ae_eq_max (h : IsRelativeRanks μ n R) (hR : ∀ i, Measurable (R i))
    (hn : 0 < n) (hw : ∀ i, i + 1 < n → ((i : ℝ) + 2)⁻¹ * ∑ r ∈ Finset.range (i + 2),
      max (p (i + 1) r) (w (i + 1)) = w i) (hwn : ∀ r < n, w (n - 1) ≤ p (n - 1) r)
    {i : ℕ} (hi : i ≤ n - 1) :
    snellEnvelope μ (rankFiltration R hR) (fun k ω ↦ p k (R k ω)) (n - 1) i =ᵐ[μ]
      fun ω ↦ max (p i (R i ω)) (w i) := by
  have := h.isProbabilityMeasure
  obtain ⟨hZ, hind, hw', hwN, -⟩ := h.independentReward hR hn hw hwn
  exact snellEnvelope_ae_eq_max_of_indep
    (fun k _ ↦ (hZ k).measurable.mono ((rankFiltration R hR).le k) le_rfl) hind hw' hwN hi

/-- **The continuation value on relative ranks.** Under the hypotheses of
`TauCeti.IsRelativeRanks.snellEnvelope_ae_eq_max`, the conditional expectation of the Snell envelope
at `i + 1 < n`, given the relative ranks up to time `i`, is almost surely the constant `w i`. -/
theorem condExp_snellEnvelope_succ_ae_eq (h : IsRelativeRanks μ n R) (hR : ∀ i, Measurable (R i))
    (hw : ∀ i, i + 1 < n → ((i : ℝ) + 2)⁻¹ * ∑ r ∈ Finset.range (i + 2),
      max (p (i + 1) r) (w (i + 1)) = w i) (hwn : ∀ r < n, w (n - 1) ≤ p (n - 1) r)
    {i : ℕ} (hi : i + 1 < n) :
    μ[snellEnvelope μ (rankFiltration R hR) (fun k ω ↦ p k (R k ω)) (n - 1) (i + 1) |
      rankFiltration R hR i] =ᵐ[μ] fun _ ↦ w i := by
  have := h.isProbabilityMeasure
  obtain ⟨hZ, hind, hw', hwN, -⟩ := h.independentReward hR (by omega) hw hwn
  exact condExp_snellEnvelope_succ_ae_eq_of_indep
    (fun k _ ↦ (hZ k).measurable.mono ((rankFiltration R hR).le k) le_rfl) hind hw' hwN (by omega)

/-- **The value of stopping on relative ranks.** Let `R` be the relative ranks of `n ≥ 1` candidates
in uniformly random order, and suppose that the conditional expectation of the reward `Y i`, given
the relative ranks up to time `i`, is `p i (R i)`. If the numbers `w i` satisfy the backward
recursion `w i = (i + 2)⁻¹ * ∑ r ≤ i + 1, max (p (i + 1) r) (w (i + 1))` for `i + 1 < n`, and
`w (n - 1)` is at most every value of `p (n - 1)`, then `max (p 0 0) (w 0)` is the greatest expected
reward over stopping times of the rank filtration that stop at one of the candidates. -/
theorem isGreatest_integral_stoppedValue (h : IsRelativeRanks μ n R)
    (hR : ∀ i, Measurable (R i)) (hn : 0 < n) (hY : ∀ i < n, Integrable (Y i) μ)
    (hp : ∀ i < n, μ[Y i | rankFiltration R hR i] =ᵐ[μ] fun ω ↦ p i (R i ω))
    (hw : ∀ i, i + 1 < n → ((i : ℝ) + 2)⁻¹ * ∑ r ∈ Finset.range (i + 2),
      max (p (i + 1) r) (w (i + 1)) = w i) (hwn : ∀ r < n, w (n - 1) ≤ p (n - 1) r) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime (rankFiltration R hR) τ ∧
      (∀ ω, τ ω < n) ∧ ∫ ω, stoppedValue Y τ ω ∂μ = x} (max (p 0 0) (w 0)) := by
  have := h.isProbabilityMeasure
  obtain ⟨hZ, hind, hw', hwN, hval⟩ := h.independentReward hR hn hw hwn
  have hint (k : ℕ) (hk : k ≤ n - 1) : Integrable (fun ω ↦ p k (R k ω)) μ :=
    integrable_condExp.congr (hp k (by omega))
  have hlt (x : WithTop ℕ) : x < n ↔ x ≤ (n - 1 : ℕ) := by
    induction x with
    | top => simp
    | coe k =>
      rw [← Nat.cast_withTop, Nat.cast_lt, Nat.cast_le]
      omega
  have hiff {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (rankFiltration R hR) τ)
      (hτn : ∀ ω, τ ω ≤ (n - 1 : ℕ)) : ∫ ω, stoppedValue Y τ ω ∂μ =
        ∫ ω, stoppedValue (fun i ω ↦ p i (R i ω)) τ ω ∂μ :=
    hτ.integral_stoppedValue_eq_of_condExp_ae_eq hτn (fun i hi ↦ hY i (by omega))
      fun i hi ↦ hp i (by omega)
  have hmain := isGreatest_integral_stoppedValue_of_indep (fun k _ ↦ hZ k) hint hind hw' hwN
  rw [hval] at hmain
  simp only [hlt]
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, hτ, hτn, hx⟩ := hmain.1
    exact ⟨τ, hτ, hτn, (hiff hτ hτn).trans hx⟩
  · rintro _ ⟨τ, hτ, hτn, rfl⟩
    exact hmain.2 ⟨τ, hτ, hτn, (hiff hτ hτn).symm⟩

/-- **Optimal rules for stopping on relative ranks.** Under the hypotheses of
`TauCeti.IsRelativeRanks.isGreatest_integral_stoppedValue`, a stopping time `τ ≤ n - 1` of the rank
filtration attains the greatest expected reward `max (p 0 0) (w 0)` if almost surely, for every
`k < n - 1`, it stops at candidate `k` only when `w k ≤ p k (R k)`, and passes over candidate `k`
only when `p k (R k) ≤ w k`. -/
theorem integral_stoppedValue_eq (h : IsRelativeRanks μ n R)
    (hR : ∀ i, Measurable (R i)) (hn : 0 < n) (hY : ∀ i < n, Integrable (Y i) μ)
    (hp : ∀ i < n, μ[Y i | rankFiltration R hR i] =ᵐ[μ] fun ω ↦ p i (R i ω))
    (hw : ∀ i, i + 1 < n → ((i : ℝ) + 2)⁻¹ * ∑ r ∈ Finset.range (i + 2),
      max (p (i + 1) r) (w (i + 1)) = w i) (hwn : ∀ r < n, w (n - 1) ≤ p (n - 1) r)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (rankFiltration R hR) τ)
    (hτn : ∀ ω, τ ω ≤ (n - 1 : ℕ))
    (hstop : ∀ k < n - 1, ∀ᵐ ω ∂μ, τ ω = k → w k ≤ p k (R k ω))
    (hcont : ∀ k < n - 1, ∀ᵐ ω ∂μ, (k : WithTop ℕ) < τ ω → p k (R k ω) ≤ w k) :
    ∫ ω, stoppedValue Y τ ω ∂μ = max (p 0 0) (w 0) := by
  have := h.isProbabilityMeasure
  obtain ⟨hZ, hind, hw', hwN, hval⟩ := h.independentReward hR hn hw hwn
  have hint (k : ℕ) (hk : k ≤ n - 1) : Integrable (fun ω ↦ p k (R k ω)) μ :=
    integrable_condExp.congr (hp k (by omega))
  rw [hτ.integral_stoppedValue_eq_of_condExp_ae_eq hτn (fun i hi ↦ hY i (by omega))
    fun i hi ↦ hp i (by omega), ← hval]
  refine integral_stoppedValue_eq_of_indep
    (fun k _ ↦ (hZ k).measurable.mono ((rankFiltration R hR).le k) le_rfl) hint hind hw' hwN hτ hτn
    (fun k hk ↦ ?_) hcont
  rcases hk.lt_or_eq with hk | rfl
  · exact hstop k hk
  · exact hwN.mono fun _ hω _ ↦ hω

end TauCeti.IsRelativeRanks
