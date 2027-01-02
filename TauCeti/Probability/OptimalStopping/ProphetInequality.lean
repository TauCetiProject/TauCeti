/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppedValue.Basic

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
(`ProbabilityTheory.iIndepFun.add_measureReal_mul_le_integral_stoppedValue_hittingBtwn`). Since
`∑ cᵢ ≥ μ[(M - t)⁺] ≥ μ[M] - t`, the choice `t = μ[M] / 2` makes the bound at least `t`.

The constant `2` cannot be lowered: for `p ≠ 0`, with `X 0 = 1` and `X 1` equal to `1/p` with
probability `p` and to `0` otherwise (`TauCeti.prophetSharpReward`), every stopping time bounded by
`1` earns `1` in expectation, while the expected maximum is `2 - p`.

## Main results

* `ProbabilityTheory.iIndepFun.add_measureReal_mul_le_integral_stoppedValue_hittingBtwn`: the
  lower bound `t + q * (∑ cᵢ - t)` for the expected reward of the rule with threshold `t`.
* `ProbabilityTheory.iIndepFun.prophet_inequality`: the rule with threshold `μ[M] / 2` earns at
  least half the expected maximum.
* `TauCeti.exists_isStoppingTime_prophet_inequality`: for measurable rewards, some stopping time
  of the natural filtration bounded by `n` earns at least half the expected maximum.
* `TauCeti.integral_stoppedValue_prophetSharpReward` and
  `TauCeti.integral_max_prophetSharpReward`: for the two rewards above and `p ≠ 0`, the expected
  reward `1` of every stopping time bounded by `1` and the expected maximum `2 - p`.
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

/-- The pointwise inequality behind Samuel-Cahn's bound: the reward of the rule with threshold
`t` is at least `t`, plus the excess `(X i - t)⁺` of the reward `X i` at each time `i` before
which no reward exceeds `t`, minus `t` on the event that no reward exceeds `t`. -/
private lemma add_sum_indicator_sub_le_stoppedValue {t : ℝ} (ω : Ω) (hω : 0 ≤ X n ω) :
    t + ∑ i : Fin (n + 1),
        {ω | ∀ j < i, X j ω ≤ t}.indicator (fun ω ↦ max (X i ω - t) 0) ω -
      t * {ω | ∀ i : Fin (n + 1), X i ω ≤ t}.indicator 1 ω ≤
      stoppedValue X (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi t) 0 n) : WithTop ℕ)) ω := by
  rw [stoppedValue_of_eq (ω := ω) (Nat.cast_withTop (Function.hittingBtwn (X · ω) (Set.Ioi t) 0 n))]
  by_cases h : ∃ j ∈ Set.Icc 0 n, X j ω ∈ Set.Ioi t
  · -- The rule stops at the first time `k` at which the reward exceeds `t`.
    set k := Function.hittingBtwn (X · ω) (Set.Ioi t) 0 n
    have hkX : t < X k ω := Function.hittingBtwn_mem h
    have hkn : k < n + 1 := Nat.lt_succ_of_le (Function.hittingBtwn_le _ _ _ _)
    have hlt (j : ℕ) (hj : j < k) : X j ω ≤ t :=
      not_lt.1 (Function.notMem_of_lt_hittingBtwn (Nat.zero_le j) hj)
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
    have hτ : Function.hittingBtwn (X · ω) (Set.Ioi t) 0 n = n := by
      simp only [Function.hittingBtwn, h, ↓reduceIte]
    have hall : ω ∈ {ω | ∀ i : Fin (n + 1), X i ω ≤ t} := fun i ↦ hle i (Nat.lt_succ_iff.1 i.isLt)
    rw [hτ, Set.indicator_of_mem hall, Finset.sum_eq_zero fun i _ ↦ ?_]
    · simpa using hω
    · simp [Set.indicator_apply, hle i (Nat.lt_succ_iff.1 i.isLt)]

end TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ} {n : ℕ}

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
      ∫ ω, stoppedValue X
        (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi t) 0 n) : WithTop ℕ)) ω ∂μ := by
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
        stoppedValue X
          (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi t) 0 n) : WithTop ℕ)) ω := by
    filter_upwards [hnonneg] with ω hω using TauCeti.add_sum_indicator_sub_le_stoppedValue ω hω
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
      (integrable_stoppedValue_hittingBtwn (fun k _ hk ↦ hint k hk) measurableSet_Ioi) hpt

/-- **The prophet inequality.** Let `X 0, …, X n` be independent integrable rewards with
`X n ≥ 0` almost surely, and let `M` be their pointwise maximum. The rule that stops at the first
`X i` exceeding half the expected maximum, or at `n` if there is none, has expected reward at
least half the expected maximum. -/
theorem prophet_inequality (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ)
    (hint : ∀ i ≤ n, Integrable (X i) μ) (hnonneg : 0 ≤ᵐ[μ] X n) :
    μ[(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one X] ≤
      2 * μ[stoppedValue X fun ω ↦ (↑(Function.hittingBtwn (X · ω)
        (Set.Ioi (μ[(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one X] / 2)) 0 n) :
          WithTop ℕ)] := by
  set M := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one X
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  set t := μ[M] / 2 with ht
  -- The expected maximum exceeds `t` by at most the sum of the expected excesses over `t`.
  have hsum : μ[M] - t ≤ ∑ i ∈ Finset.range (n + 1), ∫ ω, max (X i ω - t) 0 ∂μ := by
    have h := TauCeti.integral_sup'_le_add_sum_integral_max_sub_zero Finset.nonempty_range_add_one
      (fun i hi ↦ hint i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) t
    simp only [M, Finset.sup'_apply]
    linarith
  have hbound := hindep.add_measureReal_mul_le_integral_stoppedValue_hittingBtwn hint hnonneg t
  have hS : t ≤ ∑ i ∈ Finset.range (n + 1), ∫ ω, max (X i ω - t) 0 ∂μ := by linarith
  have hq := mul_nonneg (measureReal_nonneg (μ := μ) (s := {ω | ∀ i ≤ n, X i ω ≤ t}))
    (sub_nonneg.2 hS)
  linarith

end ProbabilityTheory.iIndepFun

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ} {n : ℕ}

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
    measurableSet_Ioi, fun _ ↦ WithTop.coe_le_coe.2 (Function.hittingBtwn_le _ _ _ _),
    hindep.prophet_inequality hint hnonneg⟩

/-- The two rewards showing that the constant `2` in the prophet inequality is sharp. The first
reward is `1`, and the second is `1 / p` when the coin in `Bool` shows `true` and `0` otherwise.
Later rewards are `0`. The coin is meant to show `true` with probability `p`, so that both rewards
have mean `1` for `p ≠ 0`. -/
noncomputable def prophetSharpReward (p : unitInterval) (i : ℕ) (ω : Bool) : ℝ :=
  if i = 0 then 1 else if i = 1 ∧ ω = true then (p : ℝ)⁻¹ else 0

section ProphetSharpReward

variable (p : unitInterval)

/-- The first reward is the constant `1`. -/
@[simp]
theorem prophetSharpReward_zero : prophetSharpReward p 0 = 1 := by
  ext ω
  simp [prophetSharpReward]

/-- The second reward is `1 / p` on `true` and `0` on `false`. -/
@[simp]
theorem prophetSharpReward_one (ω : Bool) :
    prophetSharpReward p 1 ω = if ω = true then (p : ℝ)⁻¹ else 0 := by
  simp [prophetSharpReward]

/-- The rewards after the first two vanish. -/
@[simp]
theorem prophetSharpReward_add_two (i : ℕ) : prophetSharpReward p (i + 2) = 0 := by
  ext ω
  simp [prophetSharpReward]

/-- The rewards are nonnegative. -/
theorem prophetSharpReward_nonneg (i : ℕ) : 0 ≤ prophetSharpReward p i := by
  intro ω
  have := unitInterval.nonneg p
  simp only [prophetSharpReward, Pi.zero_apply]
  split_ifs <;> positivity

/-- The rewards are independent under every probability measure on `Bool`. -/
theorem iIndepFun_prophetSharpReward (μ : Measure Bool) [IsProbabilityMeasure μ] :
    iIndepFun (prophetSharpReward p) μ := by
  refine Probability.iIndepFun_of_ae_eq_const_outside_subsingleton (s := {1})
    Set.subsingleton_singleton fun i hi ↦ ?_
  match i, hi with
  | 0, _ => exact ⟨1, ae_of_all _ fun ω ↦ by simp⟩
  | i + 2, _ => exact ⟨0, ae_of_all _ fun ω ↦ by simp⟩

variable {p}

/-- For `p ≠ 0` the expected maximum of the two rewards is `2 - p`, which approaches `2` as `p`
tends to `0`. For `p = 0` the second reward is `0` and the expected maximum is `1`. -/
theorem integral_max_prophetSharpReward (hp : p ≠ 0) :
    ∫ ω, max (prophetSharpReward p 0 ω) (prophetSharpReward p 1 ω) ∂bernoulliMeasure true false p =
      2 - p := by
  have hp0 : (0 : ℝ) < p := unitInterval.pos_iff_ne_zero.2 hp
  have h1 : 1 ≤ (p : ℝ)⁻¹ := (one_le_inv₀ hp0).2 (unitInterval.le_one p)
  rw [integral_bernoulliMeasure]
  simp only [prophetSharpReward_zero, prophetSharpReward_one, Pi.one_apply, ↓reduceIte,
    Bool.false_eq_true, max_eq_right h1, max_eq_left zero_le_one, smul_eq_mul,
    mul_inv_cancel₀ hp0.ne']
  ring

/-- For `p ≠ 0`, every stopping time of the natural filtration of the rewards that is bounded by `1`
earns `1` in expectation. For `p = 0` the second reward is `0`, so the constant time `1` earns
`0`. -/
theorem integral_stoppedValue_prophetSharpReward (hp : p ≠ 0)
    {hX : ∀ i, StronglyMeasurable (prophetSharpReward p i)} {τ : Bool → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.natural (prophetSharpReward p) hX) τ) (hτ1 : ∀ ω, τ ω ≤ 1) :
    ∫ ω, stoppedValue (prophetSharpReward p) τ ω ∂bernoulliMeasure true false p = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := unitInterval.coe_ne_zero.2 hp
  have h0 : Filtration.natural (prophetSharpReward p) hX 0 = ⊥ := by
    have hconst : (fun ω (j : Set.Iic (0 : ℕ)) ↦ prophetSharpReward p j ω) = fun _ _ ↦ 1 := by
      ext ω j
      simp [Nat.le_zero.1 j.property]
    rw [Filtration.natural_eq_comap, hconst, MeasurableSpace.comap_const]
  -- Nothing is known at time `0`, so the stopping time is constant.
  rcases hτ.forall_le_or_forall_not_le_of_eq_bot h0 with hτ' | hτ'
  · have hτ0 (ω : Bool) : τ ω = (0 : ℕ) := le_antisymm (hτ' ω) bot_le
    simp [funext fun ω ↦ stoppedValue_of_eq (u := prophetSharpReward p) (hτ0 ω)]
  · have hτ1' (ω : Bool) : τ ω = (1 : ℕ) :=
      le_antisymm (hτ1 ω)
        ((WithTop.coe_covBy_coe.2 (Order.covBy_succ (0 : ℕ))).ge_of_gt (not_le.1 (hτ' ω)))
    simp_rw [funext fun ω ↦ stoppedValue_of_eq (u := prophetSharpReward p) (hτ1' ω)]
    simp [integral_bernoulliMeasure, hp0]

end ProphetSharpReward

/-- **The constant `2` in the prophet inequality cannot be lowered.** For every `c < 2` there are
a probability measure on `Bool` and independent nonnegative rewards `X 0` and `X 1` such that,
for every stopping time of their natural filtration bounded by `1`, `c` times its expected reward
is less than the expected maximum of `X 0` and `X 1`. The rewards can be taken to be
`TauCeti.prophetSharpReward p` for a small `p ≠ 0`. -/
theorem prophet_inequality_sharp {c : ℝ} (hc : c < 2) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : ℕ → Bool → ℝ)
      (hX : ∀ i, StronglyMeasurable (X i)),
      iIndepFun (fun i : Fin 2 ↦ X i) μ ∧ (∀ i, 0 ≤ X i) ∧
      ∀ τ : Bool → WithTop ℕ, IsStoppingTime (Filtration.natural X hX) τ → (∀ ω, τ ω ≤ 1) →
        c * μ[stoppedValue X τ] < μ[fun ω ↦ max (X 0 ω) (X 1 ω)] := by
  obtain ⟨p, hp0, hpc⟩ : ∃ p : ℝ, 0 < p ∧ p < min 1 (2 - c) :=
    exists_between (lt_min one_pos (sub_pos.2 hc))
  rw [lt_min_iff] at hpc
  let q : unitInterval := ⟨p, hp0.le, hpc.1.le⟩
  have hq : q ≠ 0 := unitInterval.pos_iff_ne_zero.1 hp0
  refine ⟨bernoulliMeasure true false q, inferInstance, prophetSharpReward q,
    fun _ ↦ .of_discrete, (iIndepFun_prophetSharpReward q _).precomp Fin.val_injective,
    prophetSharpReward_nonneg q, fun τ hτ hτ1 ↦ ?_⟩
  rw [integral_stoppedValue_prophetSharpReward hq hτ hτ1, integral_max_prophetSharpReward hq]
  linarith [hpc.2]

end TauCeti
