/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Probability.Distributions.Bernoulli.UniqueSuccess
public import TauCeti.Probability.OptimalStopping.Secretary.Rank.Rule
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.Field.Basic
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.OptimalStopping.Odds.LastSuccess

/-!
# Threshold rules for the secretary problem

A *threshold rule* with threshold `r` passes over the first `r - 1` candidates, numbered
`0, …, r - 2`, and stops at the first relatively best candidate after them, or at the last
candidate `n - 1` if there is none. This is the rule `TauCeti.rankRule` with target `{0}` started at
time `r - 1`, and so a stopping time of the rank filtration (`TauCeti.isStoppingTime_rankRule`).

For measurable relative ranks satisfying `TauCeti.IsRelativeRanks`, the extreme thresholds
`1` and `n` take the first and last candidates almost surely when `n ≥ 1`. For `1 ≤ r ≤ n`,
the threshold rule selects the best candidate with probability
`TauCeti.thresholdWinProb n r`, which is `1 / n` for `r = 1` and
`(r - 1) / n * ∑_{k = r}^{n} 1 / (k - 1)` otherwise. The forced stop at the last candidate does not
change this probability: when it happens, the last candidate is not relatively best, and so not
the best of all. The increments `p (r + 1) - p r = (∑_{k = r + 1}^{n} 1 / (k - 1) - 1) / n` of
`p = TauCeti.thresholdWinProb n` hold for `1 ≤ r ≤ n`. For `r < n` they compare the winning
probabilities of the thresholds `r` and `r + 1`, and so locate the best threshold: they are positive
exactly while the tail sum exceeds `1`. Outside `1 ≤ r ≤ n`, `p r` is only a formula, not a winning
probability; in particular `p (n + 1) = 0`.

## Main definitions

* `TauCeti.thresholdRule n r R`: the first `i ∈ [r - 1, n - 1]` with `R i = 0`, and `n - 1` if
  there is none. It is an abbreviation for a `TauCeti.rankRule`.
* `TauCeti.thresholdWinProb n r`: `1 / n` for `r = 1`, and `(r - 1) / n * ∑_{k = r}^{n} 1 / (k - 1)`
  otherwise.

## Main results

* `TauCeti.IsRelativeRanks.ae_thresholdRule_one_eq_zero` gives the stopping time at threshold
  one when the first record event is null-measurable.
* `TauCeti.thresholdWinProb_self` gives the winning probability at threshold `n`, where the rule
  stops at the last candidate.
* `TauCeti.integral_stoppedValue_thresholdRule`: for relative ranks of `n` candidates in uniformly
  random order and `1 ≤ r ≤ n`, the threshold rule with threshold `r` selects the best candidate
  with probability `TauCeti.thresholdWinProb n r`. It needs the record events at indices
  `r - 1 ≤ i < n` to be null-measurable.
* `TauCeti.thresholdWinProb_add_one_eq_oneSuccessProb` expresses the winning probability
  after skipping `k < n` candidates as the probability of exactly one subsequent record.
* `TauCeti.thresholdWinProb_add_two` writes the formula at `a + 2` as a multiple of the harmonic
  difference `H_b - H_a`, for `b + 1` candidates.
* `TauCeti.thresholdWinProb_of_lt` gives zero for the formula when `n < r`.
* `TauCeti.thresholdWinProb_add_one_sub`: the increments of `TauCeti.thresholdWinProb n`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, equation (3), p. 2.3.
* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391,
  Theorem 1, for the odds factorization.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n r : ℕ} {R : ℕ → Ω → ℕ}

/-- The threshold rule with threshold `r` for `n` candidates: the first candidate
`i ∈ [r - 1, n - 1]` that is relatively best (`R i = 0`), and the last candidate `n - 1` if there
is none. It passes over the candidates `0, …, r - 2`. It is an abbreviation, so the lemmas on
`TauCeti.rankRule` apply to it. -/
noncomputable abbrev thresholdRule (n r : ℕ) (R : ℕ → Ω → ℕ) : Ω → WithTop ℕ :=
  rankRule n (r - 1) (fun _ ↦ {0}) R

/-- The formula `1 / n` for `r = 1`, and `(r - 1) / n * ∑_{k = r}^{n} 1 / (k - 1)` otherwise. For
`1 ≤ r ≤ n` it is the probability that the threshold rule with threshold `r` selects the best of `n`
candidates (`TauCeti.integral_stoppedValue_thresholdRule`); outside this range it has no such
meaning. -/
noncomputable def thresholdWinProb (n r : ℕ) : ℝ :=
  if r = 1 then 1 / n else ((r : ℝ) - 1) / n * ∑ k ∈ Finset.Icc r n, 1 / ((k : ℝ) - 1)

/-- Under the relative rank law, threshold one stops at time zero almost surely when the
first record event is null-measurable. At horizon zero the rule returns zero by convention. -/
theorem IsRelativeRanks.ae_thresholdRule_one_eq_zero (h : IsRelativeRanks μ n R)
    (hm : NullMeasurableSet {ω | R 0 ω = 0} μ) : ∀ᵐ ω ∂μ, thresholdRule n 1 R ω = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Filter.Eventually.of_forall fun ω ↦ by simp
  filter_upwards [h.ae_rank_zero_eq_zero hn hm] with ω hω
  rw [thresholdRule, rankRule_const_apply, Nat.sub_self,
    Function.hittingBtwn_eq_start (Nat.zero_le _) (Set.mem_singleton_iff.mpr hω), Nat.cast_zero]

/-- The threshold rule with threshold `1` wins with probability `1 / n`. -/
@[simp]
theorem thresholdWinProb_one : thresholdWinProb n 1 = 1 / n :=
  ite_eq_left rfl

/-- The winning probability of a threshold rule with threshold `r ≠ 1`. -/
theorem thresholdWinProb_of_ne_one (hr : r ≠ 1) :
    thresholdWinProb n r = ((r : ℝ) - 1) / n * ∑ k ∈ Finset.Icc r n, 1 / ((k : ℝ) - 1) :=
  ite_eq_right hr

/-- For `r ≥ 2`, `TauCeti.thresholdWinProb n r` is `(r - 1) / n * ∑_{k = r - 1}^{n - 1} 1 / k`. -/
theorem thresholdWinProb_eq_sum_Ico (hr : 2 ≤ r) :
    thresholdWinProb n r = ((r : ℝ) - 1) / n * ∑ k ∈ Finset.Ico (r - 1) n, (k : ℝ)⁻¹ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
  rw [thresholdWinProb_of_ne_one (by omega), ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_add', Nat.add_sub_cancel]
  push_cast
  simp

/-- The threshold formula as a harmonic difference: for `a ≤ b`, its value for `b + 1` candidates
at `a + 2` is `(a + 1) / (b + 1) * (H_b - H_a)`. For `a < b` this is the winning probability of the
threshold `a + 2`; for `a = b` the threshold exceeds the number of candidates and both sides are
zero. -/
theorem thresholdWinProb_add_two {a b : ℕ} (hab : a ≤ b) :
    thresholdWinProb (b + 1) (a + 2) =
      ((a : ℝ) + 1) / (b + 1) * ((harmonic b : ℝ) - harmonic a) := by
  rw [thresholdWinProb_eq_sum_Ico (by omega), cast_harmonic_sub_harmonic_eq_sum_Ioc hab,
    show a + 2 - 1 = a + 1 by omega, Finset.Ico_add_one_add_one_eq_Ioc]
  push_cast
  ring

/-- The threshold formula vanishes beyond the last admissible threshold. -/
@[simp]
theorem thresholdWinProb_of_lt (h : n < r) : thresholdWinProb n r = 0 := by
  rcases eq_or_ne r 1 with rfl | hr
  · simp [Nat.lt_one_iff.mp h]
  simp [thresholdWinProb_of_ne_one hr, Finset.Icc_eq_empty_of_lt h]

/-- For `k < n`, the winning probability after skipping `k` candidates equals the probability
of exactly one success in independent trials `k, …, n - 1` with success probabilities
`1 / (j + 1)`. For `n ≤ k` both formulas give zero. -/
theorem thresholdWinProb_add_one_eq_oneSuccessProb (n k : ℕ) :
    thresholdWinProb n (k + 1) = oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) k n := by
  rcases le_or_gt n k with hnk | hkn
  · rw [thresholdWinProb_of_lt (Nat.lt_succ_of_le hnk), oneSuccessProb_of_le hnk]
  have hfail (j : ℕ) : 1 - ((j : ℝ) + 1)⁻¹ = j / (j + 1) := by
    rw [← one_div, one_sub_div (Nat.cast_add_one_ne_zero j), add_sub_cancel_right]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- The first candidate is a certain record.
    rw [oneSuccessProb_of_lt hkn]
    simp [hfail, Finset.prod_Ico_div_add_one hkn hkn.ne']
  rw [thresholdWinProb_eq_sum_Ico (by omega), Nat.add_sub_cancel, Nat.cast_add_one,
    add_sub_cancel_right]
  have hp (j : ℕ) (hj : j ∈ Finset.Ico k n) : ((j : ℝ) + 1)⁻¹ ≠ 1 := by
    simpa using (hk.trans_le (Finset.mem_Ico.mp hj).1).ne'
  rw [oneSuccessProb_eq_prod_mul_sum_div hp, Finset.sum_congr rfl fun j _ ↦
    inv_add_one_div_one_sub_inv_add_one (Nat.cast_add_one_ne_zero j)]
  simp only [hfail, Finset.prod_Ico_div_add_one hkn.le (hk.trans hkn).ne']

/-- Waiting for the last candidate wins with probability `1 / n` for `n ≥ 1`.
At `n = 0` both sides of the formula vanish. -/
@[simp]
theorem thresholdWinProb_self : thresholdWinProb n n = 1 / n := by
  cases n with
  | zero => simp [thresholdWinProb_of_ne_one]
  | succ k =>
    rw [thresholdWinProb_add_one_eq_oneSuccessProb, oneSuccessProb_self_add_one,
      Nat.cast_add_one, one_div]

/-- **The increments of the winning probability.** For `1 ≤ r ≤ n`,
`thresholdWinProb n (r + 1) - thresholdWinProb n r = (∑_{k = r + 1}^{n} 1 / (k - 1) - 1) / n`.
For `r < n` this is the change in the winning probability when the threshold is raised from `r` to
`r + 1`; at `r = n`, `thresholdWinProb n (n + 1) = 0` is not a winning probability. -/
theorem thresholdWinProb_add_one_sub (hr : 1 ≤ r) (hrn : r ≤ n) :
    thresholdWinProb n (r + 1) - thresholdWinProb n r =
      (∑ k ∈ Finset.Icc (r + 1) n, 1 / ((k : ℝ) - 1) - 1) / n := by
  rw [thresholdWinProb_of_ne_one (by omega)]
  push_cast
  rcases hr.eq_or_lt with rfl | hr
  · rw [thresholdWinProb_one]
    ring
  have hr1 : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hr.ne')
  rw [thresholdWinProb_of_ne_one hr.ne', ← Finset.add_sum_Ioc_eq_sum_Icc hrn,
    ← Finset.Icc_add_one_left_eq_Ioc]
  field_simp
  ring

/-- **The winning probability of a threshold rule.** For relative ranks of `n` candidates in
uniformly random order and a threshold `1 ≤ r ≤ n`, the threshold rule with threshold `r` selects
the best candidate with probability `TauCeti.thresholdWinProb n r`. Only the record events that
the rule may inspect need to be null-measurable. Both bounds on `r` matter even for measurable
ranks, since the formula gives zero at `(n, r) = (2, 0)` and `(1, 2)` while the rule wins with
probability `1 / 2` and `1`, respectively.

See Ferguson, *Optimal Stopping and Applications*, §2.1, equation (3). -/
theorem integral_stoppedValue_thresholdRule
    (hR : ∀ i ∈ Finset.Ico (r - 1) n, NullMeasurableSet {ω | R i ω = 0} μ)
    (h : IsRelativeRanks μ n R) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ ω, stoppedValue (secretaryReward n R) (thresholdRule n r R) ω ∂μ = thresholdWinProb n r := by
  -- Restrict the independent ranks to the trials inspected by the rule.
  let f : Finset.Ico (r - 1) n → Fin n := fun j ↦ ⟨j, (Finset.mem_Ico.mp j.prop).2⟩
  have hf : Function.Injective f := fun _ _ he ↦ Subtype.ext (congrArg Fin.val he)
  have hindep := (h.iIndepFun_rank.precomp hf).iIndepSet_preimage
    (s := fun _ ↦ {0}) (fun _ ↦ measurableSet_singleton 0)
  -- The rule wins exactly when one of these trials is a record.
  have hprob := thresholdWinProb_add_one_eq_oneSuccessProb n (r - 1)
  rw [Nat.sub_add_cancel hr] at hprob
  rw [hprob, thresholdRule, funext (secretaryReward_def n R),
    funext (rankRule_const_apply n (r - 1) {0} R)]
  -- Membership in the success set {0} reduces to the record condition R j ω = 0.
  have hhit (p : ℕ → ℝ) := integral_stoppedValue_lastSuccessReward_hittingBtwn
    (μ := μ) (n := n) (k := r - 1) (X := R) (S := {0}) (p := p)
  simp only [Set.mem_singleton_iff] at hhit
  refine hhit _ ?_ hR ?_ (by omega)
  · simpa only [f, Set.preimage_singleton] using hindep
  · exact fun j hj ↦ (h.measureReal_rank_eq (Finset.mem_Ico.mp hj).2 (Nat.zero_le j)).symm

end TauCeti
