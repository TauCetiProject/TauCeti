/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Optimality
public import TauCeti.Probability.OptimalStopping.Secretary.Optimality
import TauCeti.Probability.OptimalStopping.Secretary.Rank.Reward

/-!
# The Snell envelope of the secretary problem

For `n` candidates in uniformly random order, of whom only the relative ranks are observed, stopping
at candidate `i` is worth `TauCeti.secretaryAdaptedReward n R i`: the conditional probability
`(i + 1) / n` that candidate `i` is the best of all if it is relatively best, and `0` otherwise.
This file computes the Snell envelope of this reward with horizon `n - 1`, and so solves the
secretary problem by backward induction.

By independence of the ranks, the value of passing over candidate `i` is a constant, whatever has
been observed, `TauCeti.secretaryContinuationValue n i`. For `i + 1 < n` it is the winning
probability of the best threshold rule among those that start after `i`, and for `i + 1 ≥ n`, when
no candidate is left, it is `0`. The envelope at `i` is the larger of the reward and this constant.
The constants are nonincreasing in `i`, while the reward `(i + 1) / n` of a relatively best
candidate increases. The reward is at least the constant exactly from the threshold
`TauCeti.secretaryThreshold n` on, so the first time the envelope meets the reward is almost surely
the threshold rule with this threshold.

## Main definitions

* `TauCeti.secretaryContinuationValue n i`: the value of passing over candidate `i`. For `i + 1 < n`
  it is the winning probability of the threshold rule with threshold
  `max (i + 2) (secretaryThreshold n)`, and for `i + 1 ≥ n` it is `0`.

## Main results

* `TauCeti.isGreatest_secretaryContinuationValue`: for `i + 1 < n` it is the largest winning
  probability of a threshold rule that passes over candidates `0, …, i`.
* `TauCeti.secretaryContinuationValue_eq`: the backward recursion for the continuation values, and
  `TauCeti.antitone_secretaryContinuationValue`: they are nonincreasing.
* `TauCeti.secretaryContinuationValue_le_iff`: passing over candidate `i` is worth at
  most `(i + 1) / n` exactly when `secretaryThreshold n ≤ i + 1`.
* `TauCeti.snellEnvelope_secretaryAdaptedReward`: for `i ≤ n - 1` the Snell envelope at `i` is
  almost surely the larger of the reward and the continuation value.
* `TauCeti.condExp_snellEnvelope_secretaryAdaptedReward_succ`: for `i + 1 < n` the conditional
  expectation of the envelope at `i + 1`, given the ranks up to `i`, is almost surely the
  continuation value at `i`.
* `TauCeti.snellEnvelope_secretaryAdaptedReward_zero`: the envelope at time `0` is almost surely the
  constant `TauCeti.secretaryValue n`.
* `TauCeti.snellEnvelope_secretaryAdaptedReward_eq_iff`: for `i ≤ n - 1` the envelope at `i` almost
  surely meets the reward exactly at the last candidate and at the relatively best candidates from
  the threshold on.
* `TauCeti.optimalStoppingTime_secretaryAdaptedReward`: for `k ≤ n - 1` the first meeting time
  from `k` is almost surely the threshold rule with threshold `max (k + 1) (secretaryThreshold n)`.
  For `k > n - 1` both are `n - 1`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, pp. 2.1–2.3: backward
  induction for the secretary problem, and the optimality of a threshold rule.
-/

public section

open Finset MeasureTheory

namespace TauCeti

variable {n i : ℕ}

/-! ### The continuation values -/

/-- The value of passing over candidate `i` in the secretary problem with `n` candidates. For
`i + 1 < n` it is the winning probability of the threshold rule whose threshold is the larger of
`i + 2`, the least one that passes over candidate `i`, and the optimal threshold. For `i + 1 ≥ n` no
candidate is left and the value is `0` by convention: it is not a winning probability, since a
threshold rule always takes the last candidate. -/
noncomputable def secretaryContinuationValue (n i : ℕ) : ℝ :=
  thresholdWinProb n (max (i + 2) (secretaryThreshold n))

/-- The continuation value in terms of `TauCeti.thresholdWinProb`, which is the winning probability
of a threshold rule when `i + 1 < n`, and `0` otherwise. -/
theorem secretaryContinuationValue_def (n i : ℕ) :
    secretaryContinuationValue n i = thresholdWinProb n (max (i + 2) (secretaryThreshold n)) :=
  (rfl)

/-- Nothing is gained by passing over the last candidate. -/
@[simp]
theorem secretaryContinuationValue_of_le (h : n ≤ i + 1) : secretaryContinuationValue n i = 0 := by
  rw [secretaryContinuationValue_def, thresholdWinProb_of_lt (lt_max_of_lt_left (by omega))]

/-- Before the optimal threshold, the value of passing over a candidate is the value of the
problem. -/
theorem secretaryContinuationValue_of_lt (h : i + 1 < secretaryThreshold n) :
    secretaryContinuationValue n i = secretaryValue n := by
  rw [secretaryContinuationValue_def, max_eq_right (by omega), secretaryValue_def]

/-- From the optimal threshold on, the best way to pass over candidate `i`, for `i + 1 < n`, is to
accept the next relatively best candidate, or the last candidate if there is none. For `i + 1 ≥ n`
both sides are `0`. -/
theorem secretaryContinuationValue_of_ge (h : secretaryThreshold n ≤ i + 2) :
    secretaryContinuationValue n i = thresholdWinProb n (i + 2) := by
  rw [secretaryContinuationValue_def, max_eq_left h]

/-- For `i + 1 < n`, the continuation value at `i` is the largest winning probability of a threshold
rule that passes over the candidates `0, …, i`. -/
theorem isGreatest_secretaryContinuationValue (h : i + 1 < n) :
    IsGreatest (thresholdWinProb n '' Set.Icc (i + 2) n) (secretaryContinuationValue n i) := by
  have ht := secretaryThreshold_le (n := n) (by omega)
  refine ⟨⟨_, ⟨le_max_left _ _, max_le h ht⟩, (secretaryContinuationValue_def n i).symm⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases le_total (secretaryThreshold n) (i + 2) with hti | hti
  · rw [secretaryContinuationValue_of_ge hti]
    exact antitoneOn_thresholdWinProb n ⟨hti, h⟩ ⟨hti.trans hr.1, hr.2⟩ hr.1
  · rw [secretaryContinuationValue_def, max_eq_right hti, ← secretaryValue_def]
    exact (isGreatest_thresholdWinProb (by omega)).2 ⟨r, ⟨by have := hr.1; omega, hr.2⟩, rfl⟩

/-- Passing over a candidate is worth something exactly when a candidate is left. -/
@[simp]
theorem secretaryContinuationValue_pos_iff : 0 < secretaryContinuationValue n i ↔ i + 1 < n := by
  refine ⟨fun h ↦ not_le.1 fun hn ↦ h.ne' (secretaryContinuationValue_of_le hn), fun h ↦ ?_⟩
  have hle := (isGreatest_secretaryContinuationValue h).2 ⟨n, ⟨h, le_rfl⟩, rfl⟩
  rw [thresholdWinProb_self] at hle
  exact (one_div_pos.2 (Nat.cast_pos.2 (by omega))).trans_le hle

/-- The continuation values are nonnegative. -/
@[simp]
theorem secretaryContinuationValue_nonneg (n i : ℕ) : 0 ≤ secretaryContinuationValue n i := by
  rcases le_or_gt n (i + 1) with h | h
  · rw [secretaryContinuationValue_of_le h]
  · exact (secretaryContinuationValue_pos_iff.2 h).le

/-- The value of passing over a candidate is nonincreasing in time. -/
theorem antitone_secretaryContinuationValue (n : ℕ) :
    Antitone (secretaryContinuationValue n) := by
  intro i j hij
  rcases le_or_gt n (j + 1) with hj | hj
  · rw [secretaryContinuationValue_of_le hj]
    exact secretaryContinuationValue_nonneg n i
  · exact (isGreatest_secretaryContinuationValue hj).mono
      (isGreatest_secretaryContinuationValue (by omega))
      (Set.image_mono (Set.Icc_subset_Icc_left (by omega)))

/-- The threshold formula at `i + 2` is `(i + 1) / n` times the tail sum that defines
the optimal threshold. -/
private theorem thresholdWinProb_add_two_eq_mul_sum (n i : ℕ) :
    thresholdWinProb n (i + 2) =
      ((i : ℝ) + 1) / n * ∑ k ∈ Icc (i + 2) n, 1 / ((k : ℝ) - 1) := by
  rw [thresholdWinProb_of_ne_one (by omega)]
  push_cast
  ring

/-- **When to stop on a relatively best candidate.** Passing over candidate `i` is worth at most
`(i + 1) / n`, for `i < n` the probability that candidate `i` is the best of all if it is relatively
best, exactly when the optimal threshold is at most `i + 1`. For `i ≥ n` both sides hold. -/
@[simp]
theorem secretaryContinuationValue_le_iff :
    secretaryContinuationValue n i ≤ ((i : ℝ) + 1) / n ↔ secretaryThreshold n ≤ i + 1 := by
  rcases le_or_gt n i with hni | h
  · have ht : secretaryThreshold n ≤ i + 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (secretaryThreshold_le hn).trans (by omega)
    rw [secretaryContinuationValue_of_le (by omega)]
    exact iff_of_true (by positivity) ht
  have hpos : 0 < ((i : ℝ) + 1) / n := div_pos (by positivity) (Nat.cast_pos.2 (by omega))
  have hkey : thresholdWinProb n (i + 2) ≤ ((i : ℝ) + 1) / n ↔ secretaryThreshold n ≤ i + 1 := by
    rw [thresholdWinProb_add_two_eq_mul_sum, mul_le_iff_le_one_right hpos,
      secretaryThreshold_le_iff (Nat.le_add_left 1 i)]
  refine ⟨fun hle ↦ ?_, fun ht ↦ ?_⟩
  · by_contra hlt
    have hin : i + 1 < n := by have := secretaryThreshold_le (n := n) (by omega); omega
    exact hlt (hkey.1 (((isGreatest_secretaryContinuationValue hin).2
      ⟨i + 2, ⟨le_rfl, hin⟩, rfl⟩).trans hle))
  · rw [secretaryContinuationValue_of_ge (by omega)]
    exact hkey.2 ht

/-- **The backward recursion for the continuation values.** The next candidate is relatively best
with probability `1 / (i + 2)`. It is then worth the larger of `(i + 2) / n` and the value of
passing over it. Otherwise it is passed over if `i + 2 < n`. If it is the last candidate, it is
taken all the same and wins with probability `0`, which is also the continuation value at
`i + 1`. -/
theorem secretaryContinuationValue_eq (h : i + 1 < n) :
    secretaryContinuationValue n i =
      ((i : ℝ) + 2)⁻¹ * (max (((i : ℝ) + 2) / n) (secretaryContinuationValue n (i + 1)) +
        (i + 1) * secretaryContinuationValue n (i + 1)) := by
  have hi : (i : ℝ) + 2 ≠ 0 := by positivity
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hiff := secretaryContinuationValue_le_iff (n := n) (i := i + 1)
  push_cast at hiff
  rw [add_assoc, one_add_one_eq_two] at hiff
  rcases le_or_gt (secretaryThreshold n) (i + 2) with ht | ht
  · -- The next relatively best candidate is accepted.
    rw [max_eq_left (hiff.2 ht), secretaryContinuationValue_of_ge ht,
      secretaryContinuationValue_of_ge (by omega)]
    have hstep := thresholdWinProb_add_one_sub (n := n) (r := i + 2) (by omega) h
    have hform := thresholdWinProb_add_two_eq_mul_sum n (i + 1)
    push_cast at hform
    rw [show i + 1 + 2 = i + 2 + 1 by omega] at hform ⊢
    rw [sub_eq_iff_eq_add] at hstep
    rw [hform] at hstep ⊢
    field_simp at hstep ⊢
    linear_combination -((i : ℝ) + 2) * hstep
  · -- The next candidate is passed over in any case.
    rw [max_eq_right (not_le.1 (hiff.not.2 ht.not_ge)).le, secretaryContinuationValue_of_lt ht,
      secretaryContinuationValue_of_lt (by omega)]
    field_simp
    ring

/-! ### The Snell envelope -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {R : ℕ → Ω → ℕ}

/-- The adapted reward of candidate `i` as a function of the relative rank of candidate `i`. -/
private noncomputable def rankReward (n i r : ℕ) : ℝ :=
  if i < n ∧ r = 0 then ((i : ℝ) + 1) / n else 0

private theorem secretaryAdaptedReward_eq_rankReward (n : ℕ) (R : ℕ → Ω → ℕ) :
    secretaryAdaptedReward n R = fun i ω ↦ rankReward n i (R i ω) := by
  ext i ω
  simp [secretaryAdaptedReward_def, rankReward, Set.indicator_apply]

/-- The continuation values satisfy the backward recursion of
`TauCeti.IsRelativeRanks.snellEnvelope_ae_eq_max` for the adapted reward. -/
private theorem inv_mul_sum_max_rankReward (h : i + 1 < n) :
    ((i : ℝ) + 2)⁻¹ * ∑ r ∈ range (i + 2),
      max (rankReward n (i + 1) r) (secretaryContinuationValue n (i + 1)) =
        secretaryContinuationValue n i := by
  rw [secretaryContinuationValue_eq h, sum_range_succ', add_comm (∑ _ ∈ _, _)]
  simp [rankReward, h, add_assoc, one_add_one_eq_two]

private theorem secretaryContinuationValue_le_rankReward (n r : ℕ) :
    secretaryContinuationValue n (n - 1) ≤ rankReward n (n - 1) r := by
  rw [secretaryContinuationValue_of_le (by omega), rankReward]
  split_ifs <;> positivity

/-- **The Snell envelope of the secretary problem.** For measurable ranks satisfying
`TauCeti.IsRelativeRanks` and `i ≤ n - 1`, the Snell envelope at `i` is almost surely the larger of
the reward for stopping at candidate `i` and the value of passing over it. -/
theorem snellEnvelope_secretaryAdaptedReward (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hi : i ≤ n - 1) :
    snellEnvelope μ (rankFiltration R hR) (secretaryAdaptedReward n R) (n - 1) i =ᵐ[μ]
      fun ω ↦ max (secretaryAdaptedReward n R i ω) (secretaryContinuationValue n i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : i = 0 := by omega
    exact .of_forall fun ω ↦ by simp [secretaryAdaptedReward_of_le]
  rw [secretaryAdaptedReward_eq_rankReward]
  exact h.snellEnvelope_ae_eq_max hR hn (fun _ ↦ inv_mul_sum_max_rankReward)
    (fun r _ ↦ secretaryContinuationValue_le_rankReward n r) hi

/-- **The value of passing over a candidate.** For measurable ranks satisfying
`TauCeti.IsRelativeRanks` and `i + 1 < n`, the conditional expectation of the Snell envelope at
`i + 1`, given the relative ranks up to `i`, is almost surely the constant
`TauCeti.secretaryContinuationValue n i`. -/
theorem condExp_snellEnvelope_secretaryAdaptedReward_succ (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hi : i + 1 < n) :
    μ[snellEnvelope μ (rankFiltration R hR) (secretaryAdaptedReward n R) (n - 1) (i + 1) |
      rankFiltration R hR i] =ᵐ[μ] fun _ ↦ secretaryContinuationValue n i := by
  rw [secretaryAdaptedReward_eq_rankReward]
  exact h.condExp_snellEnvelope_succ_ae_eq hR (fun _ ↦ inv_mul_sum_max_rankReward)
    (fun r _ ↦ secretaryContinuationValue_le_rankReward n r) hi

/-- At time `0` the Snell envelope of the secretary problem is almost surely the constant
`TauCeti.secretaryValue n`. For `n ≥ 1` this is the optimal winning probability. For `n = 0` there
is no candidate to stop at, and both sides are `0` by convention. -/
theorem snellEnvelope_secretaryAdaptedReward_zero (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) :
    snellEnvelope μ (rankFiltration R hR) (secretaryAdaptedReward n R) (n - 1) 0 =ᵐ[μ]
      fun _ ↦ secretaryValue n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .of_forall fun ω ↦ by simp [secretaryAdaptedReward_of_le]
  have hrank := h.ae_rank_zero_eq_zero hn.ne' (hR 0 (measurableSet_singleton 0)).nullMeasurableSet
  have hiff := secretaryContinuationValue_le_iff (n := n) (i := 0)
  filter_upwards [snellEnvelope_secretaryAdaptedReward hR h (Nat.zero_le _), hrank] with ω hω hω0
  have hZ : secretaryAdaptedReward n R 0 ω = 1 / n := by
    simp [secretaryAdaptedReward_def, hn, hω0]
  rw [hω, hZ]
  rw [Nat.cast_zero, zero_add, zero_add] at hiff
  rcases (one_le_secretaryThreshold n).eq_or_lt with ht | ht
  · rw [max_eq_left (hiff.2 ht.ge), secretaryValue_def, ← ht, thresholdWinProb_one]
  · rw [max_eq_right (not_le.1 (hiff.not.2 ht.not_ge)).le, secretaryContinuationValue_of_lt ht]

/-- **The optimal stopping region of the secretary problem.** Almost surely, for `i ≤ n - 1`, the
Snell envelope at `i` equals the reward exactly when `i` is the last candidate `n - 1`, or candidate
`i` is relatively best and the optimal threshold is at most `i + 1`. -/
theorem snellEnvelope_secretaryAdaptedReward_eq_iff (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hi : i ≤ n - 1) :
    ∀ᵐ ω ∂μ, snellEnvelope μ (rankFiltration R hR) (secretaryAdaptedReward n R) (n - 1) i ω =
        secretaryAdaptedReward n R i ω ↔
      i = n - 1 ∨ secretaryThreshold n ≤ i + 1 ∧ R i ω = 0 := by
  filter_upwards [snellEnvelope_secretaryAdaptedReward hR h hi] with ω hω
  rcases hi.eq_or_lt with rfl | hi
  · simp
  have hin : i < n := by omega
  rw [hω, max_eq_left_iff]
  by_cases hr : R i ω = 0
  · simp [secretaryAdaptedReward_def, hin, hr, hi.ne]
  · have hw : ¬ secretaryContinuationValue n i ≤ 0 :=
      not_le.2 (secretaryContinuationValue_pos_iff.2 (by omega))
    simp [secretaryAdaptedReward_def, hr, hi.ne, hw]

/-- **The first meeting time is a threshold rule.** For measurable ranks satisfying
`TauCeti.IsRelativeRanks` and `k ≤ n - 1`, the first time from `k` on at which the Snell envelope of
the secretary problem meets the reward is almost surely the threshold rule with threshold
`max (k + 1) (secretaryThreshold n)`. From time `0` it is the rule with the optimal threshold. For
`k > n - 1` there is no such time, and both sides are the horizon `n - 1` by convention. -/
theorem optimalStoppingTime_secretaryAdaptedReward (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (k : ℕ) :
    optimalStoppingTime μ (rankFiltration R hR) (secretaryAdaptedReward n R) (n - 1) k =ᵐ[μ]
      thresholdRule n (max (k + 1) (secretaryThreshold n)) R := by
  rcases le_or_gt (n - 1) k with hk | hk
  · refine .of_forall fun ω ↦ ?_
    rw [optimalStoppingTime_of_le hk, thresholdRule, rankRule_of_le (by omega)]
  have ht := secretaryThreshold_le (n := n) (by omega)
  have hregion : ∀ᵐ ω ∂μ, ∀ i ≤ n - 1,
      (snellEnvelope μ (rankFiltration R hR) (secretaryAdaptedReward n R) (n - 1) i ω =
        secretaryAdaptedReward n R i ω ↔
          i = n - 1 ∨ secretaryThreshold n ≤ i + 1 ∧ R i ω = 0) :=
    ae_all_iff.2 fun i ↦ Filter.eventually_imp_distrib_left.2
      (snellEnvelope_secretaryAdaptedReward_eq_iff hR h)
  filter_upwards [hregion] with ω hω
  -- The rule stops at a time `i` in the stopping region and at no earlier time from `k` on.
  obtain ⟨i, hi⟩ : ∃ i : ℕ, thresholdRule n (max (k + 1) (secretaryThreshold n)) R ω = i :=
    ⟨_, rankRule_apply _ _ _ _ _⟩
  rw [hi, optimalStoppingTime_apply_eq_iff hk.le]
  obtain ⟨⟨hki, hin⟩, hstop, hpass⟩ := (rankRule_eq_iff (by omega)).1 hi
  refine ⟨⟨by omega, hin⟩, (hω i hin).2 ?_, fun j hj hj' ↦ ?_⟩
  · rcases hin.eq_or_lt with hin | hin
    · exact .inl hin
    · exact .inr ⟨by omega, hstop hin⟩
  · obtain ⟨hkj, hji⟩ := hj
    rcases (hω j (by omega)).1 hj' with hj | ⟨htj, hrank⟩
    · omega
    · exact hpass j ⟨by omega, hji⟩ hrank

end TauCeti
