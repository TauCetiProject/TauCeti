/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.PrefixSum
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Moments.SubGamma

/-!
# The upper confidence bound policy

The upper confidence bound index of an arm `a` at round `t` is its empirical mean plus the bonus
`√(2 c log (1/δ) / T_a(t))`, where `T_a(t)` is its number of plays before round `t`, and it is
`⊤` while the arm has not been played. A UCB policy plays, in every round, an arm of largest
index, with ties broken in any way; it is specified through `TauCeti.Bandit.Policy.PlaysIn` by
the sets of arms of largest index.

On a bandit whose centred reward laws are `c`-sub-Gaussian, the bonus is calibrated so that the
index of an optimal arm stays above its mean, and the index of a suboptimal arm `a` falls below
the largest mean once `a` has about `8 c log (1/δ) / Δ_a²` plays, where `Δ_a` is the gap of `a`.
Both statements hold up to an event of small probability, by the concentration of the first
rewards of an arm under every policy (`TauCeti.Bandit.measureReal_exists_empMean_add_sqrt_lt_le`
and `TauCeti.Bandit.hasSubgaussianMGF_prefixNoise`). This bounds the expected number of plays
of a suboptimal arm, and the regret decomposition turns it into a regret bound.

## Main definitions

* `TauCeti.Bandit.ucbIndex c δ a t ω`: the upper confidence bound index of the arm `a` at round
  `t`, with values in `EReal`.
* `TauCeti.Bandit.ucbArms c δ t ω`: the arms of largest index at round `t`.
* `TauCeti.Bandit.IsUCB c δ π`: the policy `π` plays in the sets `ucbArms c δ`.

## Main statements

* `TauCeti.Bandit.IsUCB.integral_pullCount_le_of_le_one`: for a confidence level `δ ∈ (0, 1]`,
  a suboptimal arm `a` has at most `8 c log (1/δ) / Δ_a² + 1 + n (n + 1) δ` expected plays in
  the first `n` rounds.
* `TauCeti.Bandit.IsUCB.integral_pullCount_le`: with `δ = 1 / n²`, a suboptimal arm `a` has at
  most `3 + 16 c log n / Δ_a²` expected plays in the first `n` rounds.
* `TauCeti.Bandit.ucb_regret_le`: the regret of a UCB policy with `δ = 1 / n²` after `n` rounds
  is at most `3 ∑ Δ_a + ∑_{Δ_a > 0} 16 c log n / Δ_a`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), equation (7.2), Algorithm 3 and
  Theorem 7.1, for variance proxy `1`.
* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit
  problem*, Machine Learning 47 (2002), Theorem 1, for rewards in `[0, 1]`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι]

section Index

/-- The upper confidence bound index of the arm `a` at round `t` of the trajectory `ω`, for the
variance proxy `c` and the confidence level `δ`: `⊤` if `a` is not played before round `t`, and
otherwise its empirical mean plus `√(2 c log (1/δ) / T)`, where `T` is its number of plays
before round `t`. -/
def ucbIndex (c : ℝ≥0) (δ : ℝ) (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) : EReal :=
  if pullCount a t ω = 0 then ⊤
  else ((empMean a t ω + √(2 * c * Real.log (1 / δ) / pullCount a t ω) : ℝ) : EReal)

variable {c : ℝ≥0} {δ : ℝ} {a : ι} {t : ℕ} {ω : ℕ → ι × ℝ}

/-- The index of an arm that is not played before round `t` is `⊤`. -/
theorem ucbIndex_of_pullCount_eq_zero (h : pullCount a t ω = 0) : ucbIndex c δ a t ω = ⊤ := by
  simp [ucbIndex, h]

/-- The index of an arm that is played before round `t` is its empirical mean plus the
confidence bonus. -/
theorem ucbIndex_of_pullCount_ne_zero (h : pullCount a t ω ≠ 0) :
    ucbIndex c δ a t ω = ((empMean a t ω + √(2 * c * Real.log (1 / δ) / pullCount a t ω) : ℝ) :
      EReal) := by
  simp [ucbIndex, h]

/-- Every index at round `0` is `⊤`. -/
@[simp]
theorem ucbIndex_zero : ucbIndex c δ a 0 ω = ⊤ :=
  ucbIndex_of_pullCount_eq_zero pullCount_zero

/-- The index is a measurable function of the trajectory. -/
@[fun_prop]
theorem measurable_ucbIndex [MeasurableSpace ι] [MeasurableSingletonClass ι] (c : ℝ≥0) (δ : ℝ)
    (a : ι) (t : ℕ) : Measurable (ucbIndex c δ a t) :=
  Measurable.ite ((measurable_pullCount a t) (measurableSet_singleton 0)) measurable_const
    (measurable_coe_real_ereal.comp (by fun_prop))

/-- The index at round `t` depends only on the rounds before `t`. -/
theorem dependsOn_ucbIndex (c : ℝ≥0) (δ : ℝ) (a : ι) (t : ℕ) :
    DependsOn (ucbIndex c δ a t) (Set.Iio t) := by
  intro ω ω' h
  simp only [ucbIndex, dependsOn_pullCount a t h, dependsOn_empMean a t h]

end Index

section Arms

/-- The arms of largest upper confidence bound index at round `t` of the trajectory `ω`. -/
def ucbArms (c : ℝ≥0) (δ : ℝ) (t : ℕ) (ω : ℕ → ι × ℝ) : Set ι :=
  {a | ∀ b, ucbIndex c δ b t ω ≤ ucbIndex c δ a t ω}

variable {c : ℝ≥0} {δ : ℝ} {a : ι} {t : ℕ} {ω : ℕ → ι × ℝ}

/-- Membership in `TauCeti.Bandit.ucbArms`. -/
theorem mem_ucbArms : a ∈ ucbArms c δ t ω ↔ ∀ b, ucbIndex c δ b t ω ≤ ucbIndex c δ a t ω :=
  Iff.rfl

/-- With finitely many arms, some arm has the largest index in every round. -/
theorem ucbArms_nonempty [Finite ι] [Nonempty ι] (c : ℝ≥0) (δ : ℝ) (t : ℕ) (ω : ℕ → ι × ℝ) :
    (ucbArms c δ t ω).Nonempty :=
  Finite.exists_max fun b ↦ ucbIndex c δ b t ω

/-- The arms of largest index at round `t` are determined by the rounds before `t`. -/
theorem dependsOn_ucbArms (c : ℝ≥0) (δ : ℝ) (t : ℕ) :
    DependsOn (ucbArms (ι := ι) c δ t) (Set.Iio t) := by
  intro ω ω' h
  ext a
  simp only [mem_ucbArms, dependsOn_ucbIndex c δ _ t h]

/-- For countably many arms, each arm has the largest index on a measurable set of
trajectories. -/
theorem measurableSet_mem_ucbArms [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (c : ℝ≥0) (δ : ℝ) (t : ℕ) (a : ι) : MeasurableSet {ω | a ∈ ucbArms c δ t ω} := by
  simp only [mem_ucbArms, Set.ofPred_forall]
  exact .iInter fun b ↦ measurableSet_le (measurable_ucbIndex c δ b t) (measurable_ucbIndex c δ a t)

end Arms

section Policy

variable [MeasurableSpace ι]

/-- The policy `π` is an upper confidence bound policy for the variance proxy `c` and the
confidence level `δ`: in every round it plays an arm of largest index
`TauCeti.Bandit.ucbIndex c δ`, ties broken in any way. The condition is imposed at every history,
as in `TauCeti.Bandit.Policy.PlaysIn`. -/
def IsUCB (c : ℝ≥0) (δ : ℝ) (π : Policy ι) : Prop :=
  π.PlaysIn (ucbArms c δ)

/-- Unfolding `TauCeti.Bandit.IsUCB`. -/
theorem isUCB_iff {c : ℝ≥0} {δ : ℝ} {π : Policy ι} : IsUCB c δ π ↔ π.PlaysIn (ucbArms c δ) :=
  Iff.rfl

end Policy

section Regret

variable {c : ℝ≥0} {δ : ℝ} {n u : ℕ}

-- If every round plays an arm of largest index, the arm `a` has at most `u` plays before round
-- `n` as soon as the index of the arm `b` stays above its mean, the first `u` rewards of `a` do
-- not exceed their mean by more than the bonus, and twice the bonus after `u` plays is below
-- the difference of the means: in the round where `a` gets its `u + 1`-st play, its index would
-- be below the mean of `b` and so below the index of `b`.
private lemma pullCount_le_of_forall_mem_ucbArms (ν : ι → ProbabilityMeasure ℝ) {a b : ι}
    {ω : ℕ → ι × ℝ} (hω : ∀ t, (ω t).1 ∈ ucbArms c δ t ω) (hu : u ≠ 0)
    (hgap : 2 * √(2 * c * Real.log (1 / δ) / u) < mean ν b - mean ν a)
    (hb : ∀ t ≤ n, pullCount b t ω ≠ 0 →
      mean ν b ≤ empMean b t ω + √(2 * c * Real.log (1 / δ) / pullCount b t ω))
    (ha : prefixNoise ν a u n ω ≤ √(2 * (c * u) * Real.log (1 / δ))) :
    pullCount a n ω ≤ u := by
  by_contra hlt
  obtain ⟨t, htn, hta, htu⟩ := exists_lt_pullCount_eq_of_lt_pullCount (not_le.1 hlt)
  have hmax := mem_ucbArms.1 (hω t) b
  rw [hta, ucbIndex_of_pullCount_ne_zero (a := a) (by omega), htu] at hmax
  set B := √(2 * c * Real.log (1 / δ) / u)
  -- The first `u` rewards of `a` are the rewards of its plays before round `t`.
  have hemp : empMean a t ω - mean ν a ≤ B := by
    have hu' : (0 : ℝ) < u := Nat.cast_pos.2 (Nat.pos_of_ne_zero hu)
    have h := prefixNoise_pullCount_of_le ν a htn.le ω
    rw [htu] at h
    rw [h, show 2 * (c * u) * Real.log (1 / δ) = 2 * c * Real.log (1 / δ) * u by ring,
      Real.sqrt_mul_eq_mul_sqrt_div _ hu'.le] at ha
    exact le_of_mul_le_mul_left ha hu'
  by_cases hbt : pullCount b t ω = 0
  · rw [ucbIndex_of_pullCount_eq_zero hbt, top_le_iff] at hmax
    exact EReal.coe_ne_top _ hmax
  · rw [ucbIndex_of_pullCount_ne_zero hbt, EReal.coe_le_coe_iff] at hmax
    linarith [hb t htn.le hbt]

-- The expected pull count is at most `u` plus `n` times the probability of more than `u` plays.
private lemma integral_pullCount_le_add_mul_measureReal [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure (ℕ → ι × ℝ)) [IsProbabilityMeasure μ] (a : ι)
    (u n : ℕ) :
    ∫ ω, (pullCount a n ω : ℝ) ∂μ ≤ u + n * μ.real {ω | u < pullCount a n ω} := by
  have hS : MeasurableSet {ω | u < pullCount a n ω} :=
    measurableSet_lt measurable_const (measurable_pullCount a n)
  have hle (ω : ℕ → ι × ℝ) : (pullCount a n ω : ℝ) ≤
      u + n * Set.indicator {ω | u < pullCount a n ω} 1 ω := by
    have hn : (pullCount a n ω : ℝ) ≤ n := Nat.cast_le.2 pullCount_le
    by_cases h : u < pullCount a n ω
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      linarith [(u.cast_nonneg : (0 : ℝ) ≤ u)]
    · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      exact Nat.cast_le.2 (not_lt.1 h)
  calc ∫ ω, (pullCount a n ω : ℝ) ∂μ
      ≤ ∫ ω, (u + n * Set.indicator {ω | u < pullCount a n ω} 1 ω : ℝ) ∂μ := by
        refine integral_mono ?_ ?_ hle
        · exact Integrable.of_bound (by fun_prop) n (.of_forall fun ω ↦ by
            rw [Real.norm_natCast]
            exact Nat.cast_le.2 pullCount_le)
        · exact (integrable_const _).add (((integrable_const 1).indicator hS).const_mul _)
    _ = u + n * μ.real {ω | u < pullCount a n ω} := by
        rw [integral_add (integrable_const _) (((integrable_const 1).indicator hS).const_mul _),
          integral_const_mul, integral_indicator_one hS, integral_const, probReal_univ, one_smul]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {ν : ι → ProbabilityMeasure ℝ}
  {π : Policy ι}

-- The probability that a UCB policy plays the arm `a` more than `u` times before round `n`, when
-- twice the bonus after `u` plays is below the difference of the means of `b` and `a`.
private lemma IsUCB.measureReal_lt_pullCount_le [Countable ι]
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hπ : IsUCB c δ π) {a b : ι} (hu : u ≠ 0)
    (hgap : 2 * √(2 * c * Real.log (1 / δ) / u) < mean ν b - mean ν a) :
    (banditLaw ν π).real {ω | u < pullCount a n ω} ≤
      (n + 1) * Real.exp (-Real.log (1 / δ)) := by
  set L := Real.log (1 / δ)
  have hae : ∀ᵐ ω ∂banditLaw ν π, ∀ t, (ω t).1 ∈ ucbArms c δ t ω := by
    rw [banditLaw_def]
    exact ae_forall_mem_of_playsIn _ hπ
  -- The index of `b` falls below its mean at some round, or the first `u` rewards of `a` exceed
  -- their mean by more than the bonus.
  let E₁ := {ω | ∃ t ≤ n, pullCount b t ω ≠ 0 ∧
    empMean b t ω + √(2 * c * L / pullCount b t ω) < mean ν b}
  let E₂ := {ω | √(2 * ((c * u : ℝ≥0) : ℝ) * L) + ((0 : ℝ≥0) : ℝ) * L < prefixNoise ν a u n ω}
  have h₁ : (banditLaw ν π).real E₁ ≤ n * Real.exp (-L) :=
    measureReal_exists_empMean_add_sqrt_lt_le ν π b (hν b) L n
  have h₂ : (banditLaw ν π).real E₂ ≤ Real.exp (-L) :=
    (hasSubgaussianMGF_prefixNoise ν π a (hν a) u n).hasSubgammaMGF.measureReal_gt_sqrt_add_le L
  have hsub : {ω | u < pullCount a n ω} ≤ᵐ[banditLaw ν π] (E₁ ∪ E₂ : Set _) := by
    filter_upwards [hae] with ω hω hlt
    by_contra hE
    simp only [Set.mem_union, not_or, E₁, E₂, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
      NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_mul, NNReal.coe_natCast] at hE
    exact not_le.2 hlt
      (pullCount_le_of_forall_mem_ucbArms ν hω hu hgap (fun t ht ↦ hE.1 t ht) hE.2)
  calc (banditLaw ν π).real {ω | u < pullCount a n ω}
      ≤ (banditLaw ν π).real (E₁ ∪ E₂) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ (banditLaw ν π).real E₁ + (banditLaw ν π).real E₂ := measureReal_union_le _ _
    _ ≤ (n + 1) * Real.exp (-L) := by linarith

variable [Fintype ι] [Nonempty ι]

/-- **Expected pull counts of a UCB policy.** On a bandit whose centred reward laws are
`c`-sub-Gaussian, a UCB policy with confidence level `δ ∈ (0, 1]` plays an arm `a` of positive
gap `Δ_a` at most `8 c log (1/δ) / Δ_a² + 1 + n (n + 1) δ` times in expectation in the first `n`
rounds. -/
theorem IsUCB.integral_pullCount_le_of_le_one
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hπ : IsUCB c δ π) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {a : ι} (ha : 0 < gap ν a) :
    ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤
      8 * c * Real.log (1 / δ) / gap ν a ^ 2 + 1 + n * (n + 1) * δ := by
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty (mean ν)
  have hgap : gap ν a = mean ν b - mean ν a := by rw [gap_def, hb]
  set L := Real.log (1 / δ)
  have hL : 0 ≤ L := Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hδ |>.2 hδ₁)
  have hx : 0 ≤ 8 * c * L / gap ν a ^ 2 := by positivity
  -- After `u` plays twice the bonus is below the gap.
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌊8 * c * L / gap ν a ^ 2⌋₊ + 1 := ⟨_, rfl⟩
  have hu' : (0 : ℝ) < u := by rw [hu]; positivity
  have hlt : 8 * c * L / gap ν a ^ 2 < u := by
    rw [hu]
    push_cast
    exact Nat.lt_floor_add_one _
  have hbonus : 2 * √(2 * c * L / u) < mean ν b - mean ν a := by
    rw [← hgap, show 2 * √(2 * c * L / u) = √(8 * c * L / u) by
      rw [show 8 * (c : ℝ) * L / u = 2 ^ 2 * (2 * c * L / u) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]]
    refine (Real.sqrt_lt' ha).2 ?_
    rw [div_lt_iff₀ hu', ← div_lt_iff₀' (by positivity)]
    exact hlt
  have hP := hπ.measureReal_lt_pullCount_le (n := n) hν (by omega) hbonus
  rw [show Real.exp (-L) = δ by rw [← Real.log_inv, one_div, inv_inv, Real.exp_log hδ]] at hP
  calc ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π
      ≤ u + n * (banditLaw ν π).real {ω | u < pullCount a n ω} :=
        integral_pullCount_le_add_mul_measureReal _ a u n
    _ ≤ (8 * c * L / gap ν a ^ 2 + 1) + n * ((n + 1) * δ) := by
        gcongr
        rw [hu]
        push_cast
        exact add_le_add_left (Nat.floor_le hx) 1
    _ = 8 * c * L / gap ν a ^ 2 + 1 + n * (n + 1) * δ := by ring

/-- **Expected pull counts of UCB.** On a bandit whose centred reward laws are
`c`-sub-Gaussian, a UCB policy with confidence level `1 / n²` plays an arm `a` of positive gap
`Δ_a` at most `3 + 16 c log n / Δ_a²` times in expectation in the first `n` rounds. -/
theorem IsUCB.integral_pullCount_le
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hπ : IsUCB c (1 / (n : ℝ) ^ 2) π) {a : ι} (ha : 0 < gap ν a) :
    ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤ 3 + 16 * c * Real.log n / gap ν a ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hδ : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
  have hδ₁ : 1 / (n : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hn'
  refine (hπ.integral_pullCount_le_of_le_one hν hδ hδ₁ ha).trans ?_
  rw [one_div_one_div, Real.log_pow]
  have h2 : (n : ℝ) * (n + 1) * (1 / (n : ℝ) ^ 2) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h16 : 8 * (c : ℝ) * ((2 : ℕ) * Real.log n) / gap ν a ^ 2 =
      16 * c * Real.log n / gap ν a ^ 2 := by
    push_cast
    ring
  linarith

/-- **Regret of UCB.** On a bandit whose centred reward laws are `c`-sub-Gaussian, the regret of
a UCB policy with confidence level `1 / n²` after `n` rounds is at most
`3 ∑ Δ_a + ∑_{Δ_a > 0} 16 c log n / Δ_a`, where `Δ_a` is the gap of the arm `a`. -/
theorem ucb_regret_le (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hπ : IsUCB c (1 / (n : ℝ) ^ 2) π) :
    regret ν π n ≤ 3 * ∑ a, gap ν a + ∑ a with 0 < gap ν a, 16 * c * Real.log n / gap ν a := by
  have hint (a : ι) : Integrable (fun x ↦ x) (ν a : Measure ℝ) := by
    simpa only [Pi.add_def, sub_add_cancel] using
      (hν a).integrable.add (integrable_const (mean ν a))
  rw [regret_eq_sum_gap_mul_integral_pullCount π hint, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rcases (gap_nonneg ν a).eq_or_lt with h | h
  · simp [← h]
  simp only [h, ↓reduceIte]
  calc gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π
      ≤ gap ν a * (3 + 16 * c * Real.log n / gap ν a ^ 2) :=
        mul_le_mul_of_nonneg_left (hπ.integral_pullCount_le hν h) h.le
    _ = 3 * gap ν a + 16 * c * Real.log n / gap ν a := by
        field_simp

end Regret

end TauCeti.Bandit
