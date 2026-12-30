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

The upper confidence bound index of an arm `a` at time `t`, for a variance proxy `c` and a
confidence level `δ`, is `⊤` if the arm has not been played before round `t`, and otherwise its
empirical mean plus the confidence width `√(2 c log (1/δ) / T_a(t))`, where `T_a(t)` is its pull
count. A UCB policy plays, in every round, an arm of largest index, with ties broken in any way.

## Main definitions

* `TauCeti.Bandit.ucbIndex c δ a t ω`: the index of the arm `a` at time `t`, in `EReal`.
* `TauCeti.Bandit.IsUCB c δ π`: the policy `π` plays an arm of largest index at every history.

## Main statements

* `TauCeti.Bandit.exists_isUCB`: for a finite nonempty type of arms with measurable singletons,
  a deterministic UCB policy exists.
* `TauCeti.Bandit.IsUCB.integral_pullCount_le`: for a UCB policy with `δ = 1 / n²`, if the
  centred reward laws of an arm `a` of gap `Δ_a > 0` and of an optimal arm are `c`-sub-Gaussian,
  the expected number of plays of `a` in the first `n` rounds is at most `3 + 16 c log n / Δ_a²`.
* `TauCeti.Bandit.IsUCB.regret_le`: for a UCB policy with `δ = 1 / n²`, if all centred reward
  laws are `c`-sub-Gaussian, the regret after `n` rounds is at most
  `3 ∑ₐ Δ_a + ∑_{Δ_a > 0} 16 c log n / Δ_a`.

The concentration inputs are the union bound
`TauCeti.Bandit.measureReal_exists_empMean_add_sqrt_lt_le` for an optimal arm and the strict
sub-gamma tail bound for the first rewards of `a`, which also covers the variance proxy `0`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), equation (7.2), Algorithm 3 and
  Theorem 7.1, there for `c = 1`.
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

/-- The upper confidence bound index of the arm `a` at time `t` on the trajectory `ω`, for the
variance proxy `c` and the confidence level `δ`: `⊤` if `a` is not played before round `t`, and
otherwise `empMean a t ω + √(2 c log (1/δ) / pullCount a t ω)`. -/
def ucbIndex (c : ℝ≥0) (δ : ℝ) (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) : EReal :=
  if pullCount a t ω = 0 then ⊤
  else ((empMean a t ω + √(2 * c * Real.log (1 / δ) / pullCount a t ω) : ℝ) : EReal)

variable {c : ℝ≥0} {δ : ℝ} {a : ι} {t : ℕ} {ω : ℕ → ι × ℝ}

/-- Unfolding `TauCeti.Bandit.ucbIndex`. -/
theorem ucbIndex_def (c : ℝ≥0) (δ : ℝ) (a : ι) (t : ℕ) (ω : ℕ → ι × ℝ) :
    ucbIndex c δ a t ω = if pullCount a t ω = 0 then ⊤
      else ((empMean a t ω + √(2 * c * Real.log (1 / δ) / pullCount a t ω) : ℝ) : EReal) :=
  (rfl)

/-- An arm that has not been played has index `⊤`. -/
@[simp]
theorem ucbIndex_of_pullCount_eq_zero (h : pullCount a t ω = 0) : ucbIndex c δ a t ω = ⊤ := by
  simp [ucbIndex_def, h]

/-- The index of an arm that has been played is its empirical mean plus the confidence width. -/
theorem ucbIndex_of_pullCount_ne_zero (h : pullCount a t ω ≠ 0) :
    ucbIndex c δ a t ω = ((empMean a t ω + √(2 * c * Real.log (1 / δ) / pullCount a t ω) : ℝ) :
      EReal) := by
  simp [ucbIndex_def, h]

/-- The index is `⊤` exactly when the arm has not been played. -/
@[simp]
theorem ucbIndex_eq_top_iff : ucbIndex c δ a t ω = ⊤ ↔ pullCount a t ω = 0 := by
  by_cases h : pullCount a t ω = 0
  · simp [h]
  · simp [ucbIndex_of_pullCount_ne_zero h, h]

/-- The index is a measurable function of the trajectory. -/
@[fun_prop]
theorem measurable_ucbIndex [MeasurableSpace ι] [MeasurableSingletonClass ι] (c : ℝ≥0) (δ : ℝ)
    (a : ι) (t : ℕ) : Measurable (ucbIndex c δ a t) := by
  unfold ucbIndex
  exact Measurable.ite ((measurable_pullCount a t) (measurableSet_singleton 0)) measurable_const
    (Measurable.coe_real_ereal (by fun_prop))

/-- The index at time `t` depends only on the rounds before `t`. -/
theorem dependsOn_ucbIndex (c : ℝ≥0) (δ : ℝ) (a : ι) (t : ℕ) :
    DependsOn (ucbIndex c δ a t) (Set.Iio t) := by
  intro ω ω' h
  simp only [ucbIndex_def, dependsOn_pullCount a t h, dependsOn_empMean a t h]

end Index

section Policy

variable [MeasurableSpace ι]

/-- The policy `π` is a UCB policy for the variance proxy `c` and the confidence level `δ`: at
every history it plays an arm of largest `TauCeti.Bandit.ucbIndex c δ`, ties broken in any way. -/
def IsUCB (c : ℝ≥0) (δ : ℝ) (π : Policy ι) : Prop :=
  π.PlaysIn fun t ω ↦ {a | ∀ b, ucbIndex c δ b t ω ≤ ucbIndex c δ a t ω}

/-- Unfolding `TauCeti.Bandit.IsUCB`. -/
theorem isUCB_iff {c : ℝ≥0} {δ : ℝ} {π : Policy ι} :
    IsUCB c δ π ↔ π.PlaysIn fun t ω ↦ {a | ∀ b, ucbIndex c δ b t ω ≤ ucbIndex c δ a t ω} :=
  Iff.rfl

/-- For a finite nonempty type of arms with measurable singletons, a deterministic UCB policy
exists for every variance proxy and confidence level. -/
theorem exists_isUCB [MeasurableSingletonClass ι] [Finite ι] [Nonempty ι] (c : ℝ≥0) (δ : ℝ) :
    ∃ (a₀ : ι) (f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι) (hf : ∀ n, Measurable (f n)),
      IsUCB c δ (Policy.deterministic a₀ f hf) := by
  refine Policy.exists_playsIn (fun t ω ↦ ?_) (fun t ω ω' h ↦ ?_) (fun t a ↦ ?_)
  · exact Finite.exists_max fun a ↦ ucbIndex c δ a t ω
  · simp only [dependsOn_ucbIndex c δ _ t h]
  · simp only [Set.mem_ofPred_eq]
    rw [Set.ofPred_forall]
    exact .iInter fun b ↦
      measurableSet_le (measurable_ucbIndex c δ b t) (measurable_ucbIndex c δ a t)

end Policy

section Regret

variable {ν : ι → ProbabilityMeasure ℝ} {c : ℝ≥0} {δ : ℝ}

-- The pathwise step: a trajectory along which the policy plays arms of largest index, the index
-- of the arm `b` stays above the mean of `b`, and the first `u ≠ 0` rewards of `a` (if there are
-- that many) give an index of `a` below that mean, has at most `u` plays of `a`.
private lemma pullCount_le_of_forall_ucbIndex_le {a b : ι} {u n : ℕ} {ω : ℕ → ι × ℝ}
    (hu : u ≠ 0) (hω : ∀ t b, ucbIndex c δ b t ω ≤ ucbIndex c δ (ω t).1 t ω)
    (hb : ∀ t ≤ n, pullCount b t ω ≠ 0 →
      mean ν b ≤ empMean b t ω + √(2 * c * Real.log (1 / δ) / pullCount b t ω))
    (ha : u ≤ pullCount a n ω →
      prefixSum a u n ω / u + √(2 * c * Real.log (1 / δ) / u) < mean ν b) :
    pullCount a n ω ≤ u := by
  by_contra! hlt
  obtain ⟨t, htn, hat, htu⟩ := exists_arm_eq_and_pullCount_eq_of_lt_pullCount hlt
  have hemp : empMean a t ω = prefixSum a u n ω / u := by
    rw [← prefixSum_eq_of_le_pullCount htn.le htu.ge, prefixSum_eq_empMean_mul_pullCount htu.le,
      htu, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hu)]
  have hidx_a : ucbIndex c δ a t ω < mean ν b := by
    rw [ucbIndex_of_pullCount_ne_zero (htu ▸ hu), htu, hemp]
    exact EReal.coe_lt_coe_iff.2 (ha hlt.le)
  have hidx_b : (mean ν b : EReal) ≤ ucbIndex c δ b t ω := by
    by_cases h0 : pullCount b t ω = 0
    · simp [h0]
    · rw [ucbIndex_of_pullCount_ne_zero h0]
      exact EReal.coe_le_coe_iff.2 (hb t htn.le h0)
  have h := hω t b
  rw [hat] at h
  exact (hidx_b.trans h).not_gt hidx_a

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι] {π : Policy ι}

-- The first `u` rewards of a suboptimal arm `a` rarely make its index exceed the largest mean,
-- once `u` is large compared with the confidence width.
private lemma measureReal_mean_le_prefixSum_div_add_sqrt_le {a b : ι}
    (hνa : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (hb : gap ν b = 0)
    (ha : 0 < gap ν a) {u : ℕ} (hu : u ≠ 0) {L : ℝ} (hL : 8 * c * L < u * gap ν a ^ 2) (n : ℕ) :
    (banditLaw ν π).real {ω | u ≤ pullCount a n ω ∧
      mean ν b ≤ prefixSum a u n ω / u + √(2 * c * L / u)} ≤ Real.exp (-L) := by
  have hu' : (0 : ℝ) < u := Nat.cast_pos.2 (Nat.pos_of_ne_zero hu)
  have hmean : mean ν b = mean ν a + gap ν a := by
    rw [gap_def] at hb ⊢
    linarith
  set s := √(2 * c * L / u)
  have hs : s < gap ν a / 2 := by
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    rw [div_lt_iff₀ hu']
    nlinarith
  have hsq : √(2 * (c * u) * L) = u * s :=
    calc √(2 * (c * u) * L) = √(2 * c * L * u) := by congr 1; ring
      _ = u * s := Real.sqrt_mul_eq_mul_sqrt_div _ hu'.le
  refine (measureReal_mono ?_).trans
    ((hasSubgaussianMGF_prefixNoise ν π a hνa u n).hasSubgammaMGF.measureReal_gt_sqrt_add_le L)
  rintro ω ⟨hn, hω⟩
  simp only [Set.mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_zero, zero_mul,
    add_zero, prefixNoise_eq_sub, min_eq_left hn, hsq]
  rw [hmean, ← sub_le_iff_le_add, le_div_iff₀ hu'] at hω
  nlinarith

-- For any confidence level `δ`, a UCB policy plays `a` at most `u` times, except on an event of
-- probability at most `(n + 1) δ'` with `δ' = exp (-log (1 / δ))`, once `u` is large compared with
-- the confidence width of `a`.
private lemma integral_pullCount_le_add_of_isUCB {n : ℕ} (hπ : IsUCB c δ π) {a b : ι}
    (hb : gap ν b = 0) (hνb : HasSubgaussianMGF (fun x ↦ x - mean ν b) c (ν b : Measure ℝ))
    (hνa : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (ha : 0 < gap ν a)
    {u : ℕ} (hu : u ≠ 0) (huL : 8 * c * Real.log (1 / δ) < u * gap ν a ^ 2) :
    ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤
      u + n * ((n + 1) * Real.exp (-Real.log (1 / δ))) := by
  set L := Real.log (1 / δ)
  -- Outside `B₁ ∪ B₂`, and almost surely, `a` has at most `u` plays.
  set B₁ := {ω | ∃ t ≤ n, pullCount b t ω ≠ 0 ∧
    empMean b t ω + √(2 * c * L / pullCount b t ω) < mean ν b}
  set B₂ := {ω | u ≤ pullCount a n ω ∧ mean ν b ≤ prefixSum a u n ω / u + √(2 * c * L / u)}
  have hB : (banditLaw ν π).real (B₁ ∪ B₂) ≤ (n + 1) * Real.exp (-L) := by
    rw [add_mul, one_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (measureReal_exists_empMean_add_sqrt_lt_le ν π b hνb L n)
      (measureReal_mean_le_prefixSum_div_add_sqrt_le hνa hb ha hu huL n))
  refine (integral_pullCount_le_add_mul_measureReal (E := B₁ ∪ B₂) ?_).trans
    (by gcongr)
  rw [banditLaw_def]
  filter_upwards [ae_forall_mem_of_playsIn _ hπ] with ω hω hωB
  simp only [Set.mem_union, not_or, B₁, B₂, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
    not_le] at hωB
  exact pullCount_le_of_forall_ucbIndex_le hu hω (fun t ht h0 ↦ hωB.1 t ht h0) hωB.2

/-- If the centred reward laws of an optimal arm `b` and of an arm `a` of positive gap `Δ_a` are
`c`-sub-Gaussian, a UCB policy with confidence level `1 / n²` plays `a` in expectation at most
`3 + 16 c log n / Δ_a²` times in the first `n` rounds. -/
theorem IsUCB.integral_pullCount_le {n : ℕ} (hπ : IsUCB c (1 / (n : ℝ) ^ 2) π) {a b : ι}
    (hb : gap ν b = 0) (hνb : HasSubgaussianMGF (fun x ↦ x - mean ν b) c (ν b : Measure ℝ))
    (hνa : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (ha : 0 < gap ν a) :
    ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤ 3 + 16 * c * Real.log n / gap ν a ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pullCount_zero, CharP.cast_eq_zero, integral_zero, Real.log_zero, mul_zero,
      zero_div, add_zero]
    norm_num
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hL : Real.log (1 / (1 / (n : ℝ) ^ 2)) = 2 * Real.log n := by
    rw [one_div_one_div, Real.log_pow, Nat.cast_ofNat]
  have hexp : Real.exp (-Real.log (1 / (1 / (n : ℝ) ^ 2))) = 1 / (n : ℝ) ^ 2 := by
    rw [Real.exp_neg, one_div_one_div, Real.exp_log (by positivity), one_div]
  have hlog : 0 ≤ 16 * c * Real.log n / gap ν a ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hn')) (sq_nonneg _)
  -- After `u > 16 c log n / Δ_a²` plays the index of `a` is likely below the largest mean.
  set u := ⌊16 * c * Real.log n / gap ν a ^ 2⌋₊ + 1
  have huL : 8 * c * Real.log (1 / (1 / (n : ℝ) ^ 2)) < u * gap ν a ^ 2 := by
    have h := Nat.lt_floor_add_one (16 * c * Real.log n / gap ν a ^ 2)
    rw [div_lt_iff₀ (by positivity)] at h
    rw [hL]
    push_cast [u]
    linarith
  have hu_le : (u : ℝ) ≤ 16 * c * Real.log n / gap ν a ^ 2 + 1 := by
    push_cast [u]
    linarith [Nat.floor_le hlog]
  refine (integral_pullCount_le_add_of_isUCB hπ hb hνb hνa ha (Nat.succ_ne_zero _) huL).trans ?_
  have h : (n : ℝ) * ((n + 1) * (1 / (n : ℝ) ^ 2)) = 1 + 1 / n := by
    field_simp
  have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).2 hn'
  rw [hexp, h]
  linarith

/-- **Regret of the upper confidence bound policy.** For a UCB policy with confidence level
`1 / n²` on a bandit whose centred reward laws are all `c`-sub-Gaussian, the regret after `n`
rounds is at most `3 ∑ₐ Δ_a + ∑_{Δ_a > 0} 16 c log n / Δ_a`. -/
theorem IsUCB.regret_le {n : ℕ} (hπ : IsUCB c (1 / (n : ℝ) ^ 2) π)
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) :
    regret ν π n ≤
      3 * ∑ a, gap ν a + ∑ a with 0 < gap ν a, 16 * c * Real.log n / gap ν a := by
  have hint (a : ι) : Integrable (fun x ↦ x) (ν a : Measure ℝ) := by
    refine ((hν a).integrable.add (integrable_const (mean ν a))).congr (.of_forall fun x ↦ ?_)
    simp
  obtain ⟨b, hb⟩ := exists_gap_eq_zero ν
  rw [regret_eq_sum_gap_mul_integral_pullCount π hint, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  split_ifs with ha
  · calc gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π
        ≤ gap ν a * (3 + 16 * c * Real.log n / gap ν a ^ 2) :=
          mul_le_mul_of_nonneg_left (hπ.integral_pullCount_le hb (hν b) (hν a) ha) ha.le
      _ = 3 * gap ν a + 16 * c * Real.log n / gap ν a := by
          field_simp
  · rw [le_antisymm (not_lt.1 ha) (gap_nonneg ν a)]
    simp

end Regret

end TauCeti.Bandit
