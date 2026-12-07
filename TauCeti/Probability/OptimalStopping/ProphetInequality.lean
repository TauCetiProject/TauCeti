/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Martingale.OptionalSampling

/-!
# The prophet inequality

Let `X 0, …, X n` be independent integrable real rewards, observed one at a time, with `X n ≥ 0`
almost surely, and let `M` be their pointwise maximum, the reward of a prophet who sees the whole
sequence in advance. The *prophet inequality* of Krengel, Sucheston and Garling says that a
gambler who must decide when to stop using only the rewards already seen can collect at least
half of the prophet's expected reward. A single threshold achieves this: stop at the first `X i`
exceeding `t = μ[M] / 2`, or at the last reward if there is none.

The proof is Samuel-Cahn's. For an arbitrary threshold `t`, write `q` for the probability that
no reward exceeds `t` and `cᵢ = μ[(X i - t)⁺]`. On the event that the threshold rule stops at
`i` because `X i > t`, the reward is `t + (X i - t)⁺`, and independence of `X i` from the rewards
before it gives the lower bound `t + q * (∑ cᵢ - t)` for the expected reward of the rule
(`TauCeti.add_measureReal_mul_le_integral_stoppedValue_hittingBtwn`). Since
`∑ cᵢ ≥ μ[(M - t)⁺] ≥ μ[M] - t`, the choice `t = μ[M] / 2` makes the bound at least `t`.

The constant `2` cannot be lowered: with `X 0 = 1` and `X 1` equal to `B` with probability `1/B`
and to `0` otherwise, every stopping rule earns `1` in expectation, while the expected maximum is
`2 - 1/B`.

## Main results

* `TauCeti.add_measureReal_mul_le_integral_stoppedValue_hittingBtwn`: the lower bound
  `t + q * (∑ cᵢ - t)` for the expected reward of the rule with threshold `t`.
* `TauCeti.prophet_inequality`: the rule with threshold `μ[M] / 2` earns at least half the
  expected maximum.
* `TauCeti.exists_isStoppingTime_prophet_inequality`: for measurable rewards, some stopping time
  of the natural filtration bounded by `n` earns at least half the expected maximum.
* `TauCeti.prophet_inequality_sharp`: for every `c < 2` there are two independent nonnegative
  rewards whose expected maximum exceeds `c` times the expected reward of every stopping time
  bounded by `1` of their natural filtration.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 3, §3.4, equation (21) and
  Theorem 5 with the remark after its proof, pp. 3.9–3.11, and the example on p. 3.10.
* R. Kleinberg and S. M. Weinberg, *Matroid prophet inequalities*, arXiv:1201.4764 (2012), §1,
  for the threshold half the expected maximum.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ} {n : ℕ}

/-- The reward collected at the first time in `[0, n]` at which a process `X` enters a
measurable set, or at time `n` if there is none, is integrable as soon as `X 0, …, X n` are
integrable. No measurability of `X` is assumed beyond the almost everywhere strong measurability
that integrability gives. -/
theorem integrable_stoppedValue_hittingBtwn (hint : ∀ i ≤ n, Integrable (X i) μ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    Integrable (stoppedValue X fun ω ↦ (↑(hittingBtwn X s 0 n ω) : WithTop ℕ)) μ := by
  classical
  -- A strongly measurable process equal to `X` almost everywhere at the times `0, …, n`.
  let Y : ℕ → Ω → ℝ := fun i ↦
    if h : i ≤ n then (hint i h).aestronglyMeasurable.mk (X i) else 0
  have hYsm (i : ℕ) : StronglyMeasurable (Y i) := by
    by_cases h : i ≤ n
    · simpa [Y, h] using (hint i h).aestronglyMeasurable.stronglyMeasurable_mk
    · simpa [Y, h] using (stronglyMeasurable_zero : StronglyMeasurable (0 : Ω → ℝ))
  have hXY (i : ℕ) (h : i ≤ n) : X i =ᵐ[μ] Y i := by
    simpa [Y, h] using (hint i h).aestronglyMeasurable.ae_eq_mk
  have hYX : ∀ᵐ ω ∂μ, ∀ i ≤ n, Y i ω = X i ω := by
    refine ae_all_iff.2 fun i ↦ ?_
    by_cases h : i ≤ n
    · filter_upwards [hXY i h] with ω hω using fun _ ↦ hω.symm
    · exact ae_of_all _ fun _ hi ↦ absurd hi h
  have hhit : ∀ᵐ ω ∂μ, hittingBtwn Y s 0 n ω = hittingBtwn X s 0 n ω := by
    filter_upwards [hYX] with ω hω
    have hiff (j : ℕ) (hj : j ∈ Set.Icc 0 n) : Y j ω ∈ s ↔ X j ω ∈ s := by rw [hω j hj.2]
    have hex : (∃ j ∈ Set.Icc 0 n, Y j ω ∈ s) ↔ ∃ j ∈ Set.Icc 0 n, X j ω ∈ s :=
      exists_congr fun j ↦ and_congr_right (hiff j)
    have hset : Set.Icc 0 n ∩ {i | Y i ω ∈ s} = Set.Icc 0 n ∩ {i | X i ω ∈ s} := by
      ext j
      exact and_congr_right (hiff j)
    simp only [hittingBtwn, hex, hset]
  have hτ : IsStoppingTime (Filtration.natural Y hYsm)
      fun ω ↦ (↑(hittingBtwn Y s 0 n ω) : WithTop ℕ) :=
    (Filtration.stronglyAdapted_natural hYsm).adapted.isStoppingTime_hittingBtwn hs
  refine (hτ.integrable_stoppedValue_of_ae_le (N := n)
    (fun i hi ↦ (hint i hi).congr (hXY i hi))
    (ae_of_all _ fun ω ↦ WithTop.coe_le_coe.2 (hittingBtwn_le ω))).congr ?_
  filter_upwards [hYX, hhit] with ω hω hhitω
  simp only [stoppedValue, Nat.cast_withTop, WithTop.untopA, WithTop.untopD_coe, hhitω]
  exact hω _ (hittingBtwn_le ω)

/-- The pointwise inequality behind Samuel-Cahn's bound: the reward of the rule with threshold
`t` is at least `t`, plus the excess `(X i - t)⁺` of the reward `X i` at each time `i` before
which no reward exceeds `t`, minus `t` on the event that no reward exceeds `t`. -/
private lemma add_sum_indicator_sub_le_stoppedValue {t : ℝ} (ω : Ω) (hω : 0 ≤ X n ω) :
    t + ∑ i : Fin (n + 1),
        {ω | ∀ j < i, X j ω ≤ t}.indicator (fun ω ↦ max (X i ω - t) 0) ω -
      t * {ω | ∀ i : Fin (n + 1), X i ω ≤ t}.indicator 1 ω ≤
      stoppedValue X (fun ω ↦ (↑(hittingBtwn X (Set.Ioi t) 0 n ω) : WithTop ℕ)) ω := by
  simp only [stoppedValue, Nat.cast_withTop, WithTop.untopA, WithTop.untopD_coe]
  by_cases h : ∃ j ∈ Set.Icc 0 n, X j ω ∈ Set.Ioi t
  · -- The rule stops at the first time `k` at which the reward exceeds `t`.
    set k := hittingBtwn X (Set.Ioi t) 0 n ω
    have hkX : t < X k ω := hittingBtwn_mem_set h
    have hkn : k < n + 1 := Nat.lt_succ_of_le (hittingBtwn_le ω)
    have hlt (j : ℕ) (hj : j < k) : X j ω ≤ t :=
      not_lt.1 (notMem_of_lt_hittingBtwn hj (Nat.zero_le j))
    have hall : ω ∉ {ω | ∀ i : Fin (n + 1), X i ω ≤ t} := fun h' ↦ (h' ⟨k, hkn⟩).not_gt hkX
    rw [Set.indicator_of_notMem hall, Finset.sum_eq_single (⟨k, hkn⟩ : Fin (n + 1))]
    · have hmem : ω ∈ {ω | ∀ j < (⟨k, hkn⟩ : Fin (n + 1)), X j ω ≤ t} :=
        fun j hj ↦ hlt j (Fin.lt_def.1 hj)
      rw [Set.indicator_of_mem hmem]
      simp [hkX.le]
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with hik | hik
      · have hi : X i ω ≤ t := hlt i (Fin.lt_def.1 hik)
        simp [Set.indicator_apply, hi]
      · exact Set.indicator_of_notMem (fun h' ↦ (h' _ hik).not_gt hkX) _
    · simp
  · -- No reward exceeds `t`, and the rule stops at `n`.
    have hle (j : ℕ) (hj : j ≤ n) : X j ω ≤ t :=
      not_lt.1 fun hj' ↦ h ⟨j, ⟨Nat.zero_le j, hj⟩, hj'⟩
    have hτ : hittingBtwn X (Set.Ioi t) 0 n ω = n := by
      simp only [hittingBtwn, h, ↓reduceIte]
    have hall : ω ∈ {ω | ∀ i : Fin (n + 1), X i ω ≤ t} := fun i ↦ hle i (Nat.lt_succ_iff.1 i.isLt)
    rw [hτ, Set.indicator_of_mem hall, Finset.sum_eq_zero fun i _ ↦ ?_]
    · simpa using hω
    · simp [Set.indicator_apply, hle i (Nat.lt_succ_iff.1 i.isLt)]

/-- For independent rewards, the expectation of the excess `(X i - t)⁺` on the event that no
earlier reward exceeds `t` factors as the probability of that event times the expected excess. -/
private lemma integral_indicator_max_sub_eq (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ)
    (hint : ∀ i : Fin (n + 1), Integrable (X i) μ) {t : ℝ} {i : Fin (n + 1)}
    (hnull : NullMeasurableSet {ω | ∀ j < i, X j ω ≤ t} μ) :
    ∫ ω, {ω | ∀ j < i, X j ω ≤ t}.indicator (fun ω ↦ max (X i ω - t) 0) ω ∂μ =
      μ.real {ω | ∀ j < i, X j ω ≤ t} * ∫ ω, max (X i ω - t) 0 ∂μ := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  set A := {ω | ∀ j < i, X j ω ≤ t}
  let S : Finset (Fin (n + 1)) := Finset.Iio i
  let T : Finset (Fin (n + 1)) := {i}
  let φ : (S → ℝ) → ℝ := (Set.univ.pi fun _ ↦ Set.Iic t).indicator 1
  let ψ : (T → ℝ) → ℝ := fun y ↦ max (y ⟨i, Finset.mem_singleton_self i⟩ - t) 0
  have hφ : Measurable φ :=
    measurable_one.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)
  have hψ : Measurable ψ := by
    dsimp only [ψ]
    fun_prop
  have hind := (hindep.indepFun_finset₀ S T (by simp [S, T])
    fun j ↦ (hint j).aemeasurable).comp hφ hψ
  have hφA : φ ∘ (fun ω (j : S) ↦ X j ω) = A.indicator 1 := by
    ext ω
    simp [φ, A, S, Set.indicator_apply, Pi.le_def]
  have hmul : A.indicator (fun ω ↦ max (X i ω - t) 0) =
      fun ω ↦ (φ ∘ fun ω (j : S) ↦ X j ω) ω * (ψ ∘ fun ω (j : T) ↦ X j ω) ω := by
    ext ω
    rw [hφA]
    by_cases hω : ω ∈ A <;> simp [hω, ψ]
  rw [hmul, hind.integral_fun_mul_eq_mul_integral, hφA, integral_indicator₀ hnull]
  · simp [ψ]
  · exact hφA ▸ (aestronglyMeasurable_const.indicator₀ hnull)
  · exact ((hint i).sub (integrable_const t)).pos_part.aestronglyMeasurable

/-- **Samuel-Cahn's bound for a single threshold.** Let `X 0, …, X n` be independent integrable
rewards with `X n ≥ 0` almost surely, and let `t` be any threshold. The rule that stops at the
first `X i` exceeding `t`, or at `n` if there is none, has expected reward at least
`t + q * (∑ i ≤ n, μ[(X i - t)⁺] - t)`, where `q` is the probability that no reward exceeds `t`. -/
theorem add_measureReal_mul_le_integral_stoppedValue_hittingBtwn
    (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ) (hint : ∀ i ≤ n, Integrable (X i) μ)
    (hnonneg : 0 ≤ᵐ[μ] X n) (t : ℝ) :
    t + μ.real {ω | ∀ i ≤ n, X i ω ≤ t} *
        (∑ i ∈ Finset.range (n + 1), ∫ ω, max (X i ω - t) 0 ∂μ - t) ≤
      ∫ ω, stoppedValue X (fun ω ↦ (↑(hittingBtwn X (Set.Ioi t) 0 n ω) : WithTop ℕ)) ω ∂μ := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hint' (i : Fin (n + 1)) : Integrable (X i) μ := hint i (Nat.lt_succ_iff.1 i.isLt)
  let A (i : Fin (n + 1)) : Set Ω := {ω | ∀ j < i, X j ω ≤ t}
  let B : Set Ω := {ω | ∀ i : Fin (n + 1), X i ω ≤ t}
  have hB : B = {ω | ∀ i ≤ n, X i ω ≤ t} := by
    ext ω
    simp only [B, Set.mem_ofPred_eq, Fin.forall_iff, Nat.lt_succ_iff]
  have hBnull : NullMeasurableSet B μ := by
    have hB' : B = ⋂ j : Fin (n + 1), {ω | X j ω ≤ t} := by ext; simp [B]
    rw [hB']
    exact .iInter fun j ↦
      nullMeasurableSet_le (hint' j).aemeasurable aemeasurable_const
  have hAnull (i : Fin (n + 1)) : NullMeasurableSet (A i) μ := by
    have hA : A i = ⋂ j ∈ Set.Iio i, {ω | X j ω ≤ t} := by ext; simp [A]
    rw [hA]
    exact .biInter (Set.to_countable _) fun j _ ↦
      nullMeasurableSet_le (hint' j).aemeasurable aemeasurable_const
  have hg (i : Fin (n + 1)) : Integrable (fun ω ↦ max (X i ω - t) 0) μ :=
    ((hint' i).sub (integrable_const t)).pos_part
  have hS : Integrable (fun ω ↦ ∑ i : Fin (n + 1),
      (A i).indicator (fun ω ↦ max (X i ω - t) 0) ω) μ :=
    integrable_finsetSum _ fun i _ ↦ (hg i).indicator₀ (hAnull i)
  have hadd : Integrable (fun ω ↦ t + ∑ i : Fin (n + 1),
      (A i).indicator (fun ω ↦ max (X i ω - t) 0) ω) μ := (integrable_const t).add hS
  have hI : Integrable (fun ω ↦ t * B.indicator 1 ω) μ :=
    ((integrable_const (1 : ℝ)).indicator₀ hBnull).const_mul t
  have hpt : ∀ᵐ ω ∂μ, t + ∑ i : Fin (n + 1),
      (A i).indicator (fun ω ↦ max (X i ω - t) 0) ω - t * B.indicator 1 ω ≤
        stoppedValue X (fun ω ↦ (↑(hittingBtwn X (Set.Ioi t) 0 n ω) : WithTop ℕ)) ω := by
    filter_upwards [hnonneg] with ω hω using add_sum_indicator_sub_le_stoppedValue ω hω
  calc t + μ.real {ω | ∀ i ≤ n, X i ω ≤ t} *
        (∑ i ∈ Finset.range (n + 1), ∫ ω, max (X i ω - t) 0 ∂μ - t)
      ≤ t + ∑ i : Fin (n + 1), μ.real (A i) * ∫ ω, max (X i ω - t) 0 ∂μ - t * μ.real B := by
        rw [← hB, ← Fin.sum_univ_eq_sum_range (fun i ↦ ∫ ω, max (X i ω - t) 0 ∂μ), mul_sub,
          Finset.mul_sum]
        -- The event that no reward exceeds `t` is contained in each event `A i`.
        have hsum : ∑ i : Fin (n + 1), μ.real B * ∫ ω, max (X i ω - t) 0 ∂μ ≤
            ∑ i : Fin (n + 1), μ.real (A i) * ∫ ω, max (X i ω - t) 0 ∂μ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (measureReal_mono fun ω hω j _ ↦ hω j) (integral_nonneg fun ω ↦ le_max_right _ _)
        linarith
    _ = ∫ ω, t + ∑ i : Fin (n + 1),
          (A i).indicator (fun ω ↦ max (X i ω - t) 0) ω - t * B.indicator 1 ω ∂μ := by
        rw [integral_sub hadd hI, integral_add (integrable_const t) hS,
          integral_finsetSum _ fun i _ ↦ (hg i).indicator₀ (hAnull i), integral_const_mul,
          integral_indicator₀ hBnull]
        simp [A, integral_indicator_max_sub_eq hindep hint' (hAnull _)]
    _ ≤ _ := integral_mono_ae (hadd.sub hI)
      (integrable_stoppedValue_hittingBtwn hint measurableSet_Ioi) hpt

/-- **The prophet inequality.** Let `X 0, …, X n` be independent integrable rewards with
`X n ≥ 0` almost surely, and let `M` be their pointwise maximum. The rule that stops at the first
`X i` exceeding half the expected maximum, or at `n` if there is none, has expected reward at
least half the expected maximum. -/
theorem prophet_inequality (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ)
    (hint : ∀ i ≤ n, Integrable (X i) μ) (hnonneg : 0 ≤ᵐ[μ] X n) :
    let M := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one X
    μ[M] ≤ 2 * μ[stoppedValue X fun ω ↦
      (↑(hittingBtwn X (Set.Ioi (μ[M] / 2)) 0 n ω) : WithTop ℕ)] := by
  intro M
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  set t := μ[M] / 2 with ht
  have hM : Integrable M μ :=
    Finset.sup'_induction (p := fun f ↦ Integrable f μ) _ _ (fun _ hf _ hg ↦ hf.sup hg) fun i hi ↦
      hint i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hg (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      Integrable (fun ω ↦ max (X i ω - t) 0) μ :=
    ((hint i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).sub (integrable_const t)).pos_part
  -- The expected maximum exceeds `t` by at most the sum of the expected excesses over `t`.
  have hsum : μ[M] - t ≤ ∑ i ∈ Finset.range (n + 1), ∫ ω, max (X i ω - t) 0 ∂μ := by
    have hsub : μ[M] - t = ∫ ω, M ω - t ∂μ := by
      rw [integral_sub hM (integrable_const t)]
      simp
    rw [hsub, ← integral_finsetSum _ hg]
    refine integral_mono (hM.sub (integrable_const t)) (integrable_finsetSum _ hg) fun ω ↦ ?_
    have hle (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        X i ω ≤ t + ∑ j ∈ Finset.range (n + 1), max (X j ω - t) 0 := by
      have h1 := Finset.single_le_sum (f := fun j ↦ max (X j ω - t) 0)
        (fun j _ ↦ le_max_right _ _) hi
      have h2 := le_max_left (X i ω - t) 0
      linarith
    have hMω : M ω ≤ t + ∑ j ∈ Finset.range (n + 1), max (X j ω - t) 0 := by
      simpa only [M, Finset.sup'_apply] using Finset.sup'_le _ _ hle
    linarith
  have hbound := add_measureReal_mul_le_integral_stoppedValue_hittingBtwn hindep hint hnonneg t
  have hS : t ≤ ∑ i ∈ Finset.range (n + 1), ∫ ω, max (X i ω - t) 0 ∂μ := by linarith
  have hq := mul_nonneg (measureReal_nonneg (μ := μ) (s := {ω | ∀ i ≤ n, X i ω ≤ t}))
    (sub_nonneg.2 hS)
  linarith

/-- **The prophet inequality for stopping times.** If `X 0, …, X n` are independent integrable
rewards with `X n ≥ 0` almost surely and every `X i` is strongly measurable, some stopping time
of the natural filtration of `X`, bounded by `n`, has expected reward at least half the expected
maximum of `X 0, …, X n`. -/
theorem exists_isStoppingTime_prophet_inequality (hmeas : ∀ i, StronglyMeasurable (X i))
    (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ) (hint : ∀ i ≤ n, Integrable (X i) μ)
    (hnonneg : 0 ≤ᵐ[μ] X n) :
    ∃ τ : Ω → WithTop ℕ, IsStoppingTime (Filtration.natural X hmeas) τ ∧ (∀ ω, τ ω ≤ n) ∧
      μ[(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one X] ≤
        2 * μ[stoppedValue X τ] :=
  ⟨_, (Filtration.stronglyAdapted_natural hmeas).adapted.isStoppingTime_hittingBtwn
    measurableSet_Ioi, fun ω ↦ WithTop.coe_le_coe.2 (hittingBtwn_le ω),
    prophet_inequality hindep hint hnonneg⟩

/-- A stopping time bounded by `1` of a filtration that is trivial at time `0` takes the value
`0` everywhere or the value `1` everywhere. -/
private lemma eq_zero_or_eq_one_of_isStoppingTime {𝓕 : Filtration ℕ m0} (h0 : 𝓕 0 = ⊥)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ) (hτ1 : ∀ ω, τ ω ≤ 1) :
    (∀ ω, τ ω = (0 : ℕ)) ∨ ∀ ω, τ ω = (1 : ℕ) := by
  have hval (x : WithTop ℕ) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
    induction x using WithTop.recTopCoe with
    | top => simp at hx
    | coe k =>
      have hk : k ≤ 1 := WithTop.coe_le_coe.1 (hx.trans_eq WithTop.coe_one.symm)
      interval_cases k <;> simp
  have hτ0 := hτ 0
  rw [h0, MeasurableSpace.measurableSet_bot_iff] at hτ0
  rcases hτ0 with hτ0 | hτ0
  · refine Or.inr fun ω ↦ ?_
    have hω : ω ∉ {ω | τ ω ≤ (0 : ℕ)} := hτ0 ▸ Set.notMem_empty ω
    rcases hval (τ ω) (hτ1 ω) with h | h
    · exact absurd (by simp [h]) hω
    · simpa using h
  · refine Or.inl fun ω ↦ ?_
    have hω : ω ∈ {ω | τ ω ≤ (0 : ℕ)} := hτ0 ▸ Set.mem_univ ω
    simpa using hω

/-- **The constant `2` in the prophet inequality cannot be lowered.** For every `c < 2` there are
a probability measure on `Bool` and two independent nonnegative rewards `X 0` and `X 1` (with
`X i = 0` for `i ≥ 2`) such that, for every stopping time of their natural filtration bounded by
`1`, `c` times its expected reward is less than the expected maximum of `X 0` and `X 1`. Here
`X 0 = 1`, and `X 1` is `B` with probability `1 / B` and `0` otherwise, for `B = 1 + 1 / (2 - c)`:
every such stopping time earns `1` in expectation, while the expected maximum is `2 - 1 / B`. -/
theorem prophet_inequality_sharp {c : ℝ} (hc : c < 2) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : ℕ → Bool → ℝ)
      (hX : ∀ i, StronglyMeasurable (X i)),
      IndepFun (X 0) (X 1) μ ∧ (∀ i, 0 ≤ X i) ∧
      ∀ τ : Bool → WithTop ℕ, IsStoppingTime (Filtration.natural X hX) τ → (∀ ω, τ ω ≤ 1) →
        c * μ[stoppedValue X τ] < μ[fun ω ↦ max (X 0 ω) (X 1 ω)] := by
  have hc' : 0 < 2 - c := sub_pos.2 hc
  set B : ℝ := 1 + (2 - c)⁻¹
  have hB1 : 1 < B := lt_add_of_pos_right 1 (inv_pos.2 hc')
  have hB0 : 0 < B := zero_lt_one.trans hB1
  let p : unitInterval := ⟨B⁻¹, inv_nonneg.2 hB0.le, inv_le_one_of_one_le₀ hB1.le⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  have hμ (f : Bool → ℝ) : ∫ ω, f ω ∂μ = B⁻¹ * f true + (1 - B⁻¹) * f false := by
    simp [μ, integral_bernoulliMeasure, p]
  let X : ℕ → Bool → ℝ := fun i ω ↦ if i = 0 then 1 else if i = 1 ∧ ω = true then B else 0
  have hXm (i : ℕ) : StronglyMeasurable (X i) := Measurable.of_discrete.stronglyMeasurable
  have hX0 : X 0 = fun _ ↦ 1 := by
    ext ω
    simp [X]
  refine ⟨μ, inferInstance, X, hXm, ?_, fun i ω ↦ ?_, fun τ hτ hτ1 ↦ ?_⟩
  · rw [hX0]
    exact indepFun_const_left _ _
  · simp only [X, Pi.zero_apply]
    split_ifs <;> linarith
  -- The σ-algebra at time `0` is trivial, so every admissible stopping time is constant.
  have h0 : Filtration.natural X hXm 0 = ⊥ := by
    have hconst : (fun ω (j : Set.Iic (0 : ℕ)) ↦ X j ω) = fun _ _ ↦ 1 := by
      ext ω j
      simp [X, Nat.le_zero.1 j.property]
    rw [Filtration.natural_eq_comap, hconst, MeasurableSpace.comap_const]
  have hsv (ω : Bool) (k : ℕ) (h : τ ω = k) : stoppedValue X τ ω = X k ω := by
    simp only [stoppedValue, h, Nat.cast_withTop, WithTop.untopA, WithTop.untopD_coe]
  have hreward : ∫ ω, stoppedValue X τ ω ∂μ = 1 := by
    rcases eq_zero_or_eq_one_of_isStoppingTime h0 hτ hτ1 with hτ' | hτ'
    · rw [hμ, hsv true 0 (hτ' true), hsv false 0 (hτ' false)]
      simp [X]
    · rw [hμ, hsv true 1 (hτ' true), hsv false 1 (hτ' false)]
      simp [X, hB0.ne']
  have hmax : ∫ ω, max (X 0 ω) (X 1 ω) ∂μ = 2 - B⁻¹ := by
    rw [hμ]
    simp [X, hB1.le, hB0.ne']
    ring
  have hBinv : B⁻¹ < 2 - c := by
    rw [inv_lt_comm₀ hB0 hc']
    linarith
  rw [hreward, hmax]
  linarith

end TauCeti
