/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.OptimalStopping.Secretary.FinalRank
import TauCeti.Probability.OptimalStopping.Secretary.RankReward
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# The best-or-worst problem

The *best-or-worst problem* is the variant of the secretary problem in which selecting either the
best or the worst of `n` candidates counts as a success. The candidates arrive in uniformly random
order and only their relative ranks are observed. This file solves it for every `n ≥ 2`: the optimal
probability of success is
$$\frac{2 \lfloor n/2 \rfloor \, (n - \lfloor n/2 \rfloor)}{n (n - 1)},$$
twice the value of the postdoc problem, and it is attained by passing over the first `⌊n/2⌋`
candidates and then taking the first one who is best or worst so far.

Given the relative ranks up to time `i`, a candidate `i` who is best so far is the best of all with
probability `(i + 1) / n`, and one who is worst so far is the worst of all with the same probability
(`TauCeti.condExp_indicator_rankAfter_eq` with `m = 0` and `m = n - 1`). These conditional
probabilities depend only on the relative rank of candidate `i`, so the problem reduces to a
recursion for the continuation values (`TauCeti.IsRelativeRanks.isGreatest_integral_stoppedValue`).
With `V r = 2 r (n - r) / (n (n - 1))`, the continuation value at time `i` is
`V (max (i + 1) ⌊n/2⌋)`.

For `n = 1` the only candidate is the best and the worst, so the value is `1`, while the formula
gives `0`.

## Main definitions

* `TauCeti.bestOrWorstReward n R`: the indicator that candidate `i < n` is the best or the worst of
  all.
* `TauCeti.bestOrWorstReward_apply_eq_one_iff`, `TauCeti.bestOrWorstReward_apply_eq_zero_iff`:
  stopping at `i` wins exactly when `i < n` and candidate `i` is the best or the worst of all, and
  loses otherwise.
* `TauCeti.bestOrWorstRule n R`: the first candidate `i ≥ ⌊n/2⌋` with `R i = 0` or `R i = i`, and
  the last candidate if there is none.
* `TauCeti.le_bestOrWorstRule`, `TauCeti.bestOrWorstRule_le`, `TauCeti.bestOrWorstRule_eq_iff`: the
  rule stops at a time in `[⌊n/2⌋, n - 1]`, and it stops at a given `k` in this range exactly when
  no candidate in `[⌊n/2⌋, k)` is best or worst so far and candidate `k` is, unless `k = n - 1`.

## Main results

* `TauCeti.integral_stoppedValue_bestOrWorstRule` and
  `TauCeti.isGreatest_integral_stoppedValue_bestOrWorstReward`: for relative ranks of `n ≥ 2`
  candidates in uniformly random order, the rule attains the value above, and this is the greatest
  probability of selecting the best or the worst candidate.
* `TauCeti.integral_stoppedValue_bestOrWorstRule_countAbove` and
  `TauCeti.isGreatest_integral_stoppedValue_bestOrWorstReward_countAbove`: the same for the relative
  ranks of independent, identically distributed qualities without atoms.

## References

* L. Bayón, P. Fortuny Ayuso, J. M. Grau, A. M. Oller-Marcén, M. M. Ruiz, *The best-or-worst and the
  postdoc problems*, arXiv:1706.07185v1 (2017), §4, Theorems 1 and 2.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {R : ℕ → Ω → ℕ} {n i : ℕ}

/-- The reward of the best-or-worst problem: the indicator that `i < n` and either none or all of
the other `n - 1` candidates are better than candidate `i`, that is, that candidate `i` is the best
or the worst of all. -/
noncomputable def bestOrWorstReward (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) : Ω → ℝ :=
  {ω | i < n ∧ (rankAfter R i (n - 1 - i) ω = 0 ∨
    rankAfter R i (n - 1 - i) ω = n - 1)}.indicator 1

/-- The optimal rule of the best-or-worst problem: the first candidate `i ≥ ⌊n/2⌋` who is best so
far (`R i = 0`) or worst so far (`R i = i`), and the last candidate `n - 1` if there is none. -/
noncomputable def bestOrWorstRule (n : ℕ) (R : ℕ → Ω → ℕ) : Ω → WithTop ℕ :=
  fun ω ↦ (Function.hittingBtwn (fun j ↦ R j ω = 0 ∨ R j ω = j) {True} (n / 2) (n - 1) : ℕ)

/-- The reward of the best-or-worst problem as an indicator. -/
theorem bestOrWorstReward_def (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) :
    bestOrWorstReward n R i = {ω | i < n ∧ (rankAfter R i (n - 1 - i) ω = 0 ∨
      rankAfter R i (n - 1 - i) ω = n - 1)}.indicator 1 :=
  (rfl)

/-- There is no reward for stopping after the last candidate, that is, at a time `i ≥ n`. -/
@[simp]
theorem bestOrWorstReward_of_le (h : n ≤ i) : bestOrWorstReward n R i = 0 := by
  ext ω
  simp [bestOrWorstReward_def, h.not_gt]

/-- Stopping at `i` wins exactly when `i < n` and candidate `i` is the best or the worst of all. -/
@[simp]
theorem bestOrWorstReward_apply_eq_one_iff {ω : Ω} :
    bestOrWorstReward n R i ω = 1 ↔ i < n ∧ (rankAfter R i (n - 1 - i) ω = 0 ∨
      rankAfter R i (n - 1 - i) ω = n - 1) := by
  simp [bestOrWorstReward_def, Set.indicator_apply, or_iff_not_imp_left]

/-- Stopping at `i` loses exactly when `i ≥ n` or candidate `i` is neither the best nor the worst of
all. -/
@[simp]
theorem bestOrWorstReward_apply_eq_zero_iff {ω : Ω} :
    bestOrWorstReward n R i ω = 0 ↔ (i < n → rankAfter R i (n - 1 - i) ω ≠ 0 ∧
      rankAfter R i (n - 1 - i) ω ≠ n - 1) := by
  simp [bestOrWorstReward_def, Set.indicator_apply]

/-- The reward takes only the values `0` and `1`. -/
theorem bestOrWorstReward_apply_eq_zero_or_eq_one (ω : Ω) :
    bestOrWorstReward n R i ω = 0 ∨ bestOrWorstReward n R i ω = 1 := by
  rw [bestOrWorstReward_def]
  exact Set.indicator_eq_zero_or_self _ _ ω

/-- For `n ≥ 2` candidates the best and the worst are different, so for `i < n` the reward is the
sum of the indicators that candidate `i` is the best and that it is the worst of all. -/
theorem bestOrWorstReward_of_lt (hn : 2 ≤ n) (h : i < n) :
    bestOrWorstReward n R i = {ω | rankAfter R i (n - 1 - i) ω = 0}.indicator 1 +
      {ω | rankAfter R i (n - 1 - i) ω = n - 1}.indicator 1 := by
  have hdisj : Disjoint {ω | rankAfter R i (n - 1 - i) ω = 0}
      {ω | rankAfter R i (n - 1 - i) ω = n - 1} :=
    Set.disjoint_left.2 fun ω (h0 : _ = 0) (h1 : _ = n - 1) ↦ by omega
  ext ω
  rw [Pi.add_apply, ← congrFun (Set.indicator_union_of_disjoint hdisj 1) ω, bestOrWorstReward_def]
  simp [h, Set.ofPred_or]

/-- The rule of the best-or-worst problem unfolded as a hitting time. -/
theorem bestOrWorstRule_apply (n : ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    bestOrWorstRule n R ω =
      (Function.hittingBtwn (fun j ↦ R j ω = 0 ∨ R j ω = j) {True} (n / 2) (n - 1) : ℕ) :=
  (rfl)

/-- The rule of the best-or-worst problem stops at the last candidate at the latest. -/
theorem bestOrWorstRule_le (n : ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    bestOrWorstRule n R ω ≤ (n - 1 : ℕ) := by
  rw [bestOrWorstRule_apply, Nat.cast_le]
  exact Function.hittingBtwn_le _ _ _ _

/-- The rule of the best-or-worst problem passes over the first `⌊n/2⌋` candidates. -/
theorem le_bestOrWorstRule (n : ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    ((n / 2 : ℕ) : WithTop ℕ) ≤ bestOrWorstRule n R ω := by
  rw [bestOrWorstRule_apply, Nat.cast_le]
  exact Function.start_le_hittingBtwn (by omega)

/-- The rule of the best-or-worst problem stops at `k` exactly when `⌊n/2⌋ ≤ k ≤ n - 1`, candidate
`k` is best or worst so far unless `k` is the last candidate `n - 1`, and no candidate `j` with
`⌊n/2⌋ ≤ j < k` is best or worst so far. -/
theorem bestOrWorstRule_eq_iff {k : ℕ} {ω : Ω} :
    bestOrWorstRule n R ω = (k : WithTop ℕ) ↔ k ∈ Set.Icc (n / 2) (n - 1) ∧
      (k < n - 1 → R k ω = 0 ∨ R k ω = k) ∧
        ∀ j ∈ Set.Ico (n / 2) k, R j ω ≠ 0 ∧ R j ω ≠ j := by
  simp only [bestOrWorstRule_apply, Nat.cast_inj,
    Function.hittingBtwn_eq_iff (show n / 2 ≤ n - 1 by omega), Set.mem_singleton_iff, eq_iff_iff,
    iff_true, not_or, ne_eq]

/-- A candidate `i ≥ ⌊n/2⌋` whom the rule of the best-or-worst problem passes over is neither best
nor worst so far. -/
theorem rank_ne_of_lt_bestOrWorstRule {ω : Ω} (hi : n / 2 ≤ i)
    (h : (i : WithTop ℕ) < bestOrWorstRule n R ω) : R i ω ≠ 0 ∧ R i ω ≠ i := by
  rw [bestOrWorstRule_apply, Nat.cast_lt] at h
  simpa using Function.notMem_of_lt_hittingBtwn hi h

/-- For measurable relative ranks, the rule of the best-or-worst problem is a stopping time of the
rank filtration. -/
theorem isStoppingTime_bestOrWorstRule (hR : ∀ i, Measurable (R i)) :
    IsStoppingTime (rankFiltration R hR) (bestOrWorstRule n R) :=
  Adapted.isStoppingTime_hittingBtwn (u := fun j ω ↦ R j ω = 0 ∨ R j ω = j)
    (fun j ↦ (measurable_of_countable fun r : ℕ ↦ r = 0 ∨ r = j).comp
      (measurable_rankFiltration hR le_rfl)) (measurableSet_singleton True)

/-- For measurable relative ranks, the reward of the best-or-worst problem is measurable. -/
theorem measurable_bestOrWorstReward (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    Measurable (bestOrWorstReward n R i) := by
  have hm := (measurable_rankAfter hR i (n - 1 - i)).mono ((rankFiltration R hR).le _) le_rfl
  exact measurable_one.indicator ((MeasurableSet.const _).inter
    ((hm (measurableSet_singleton 0)).union (hm (measurableSet_singleton (n - 1)))))

/-- For measurable relative ranks, the reward of the best-or-worst problem is integrable for a
finite measure. -/
theorem integrable_bestOrWorstReward [IsFiniteMeasure μ] (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    Integrable (bestOrWorstReward n R i) μ := by
  refine .of_bound (measurable_bestOrWorstReward hR i).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rcases bestOrWorstReward_apply_eq_zero_or_eq_one (n := n) (R := R) (i := i) ω with h | h <;>
    simp [h]

/-! ### The conditional probabilities and the continuation values -/

/-- For `r ≤ i < n` and `n ≥ 2`, the conditional probability that candidate `i` is the best or the
worst of all, given that its relative rank is `r`. The first candidate is both best and worst so
far, and the two terms add up. -/
private noncomputable def bestOrWorstProb (n i r : ℕ) : ℝ :=
  (if r = 0 then (i + 1 : ℝ) / n else 0) + if r = i then (i + 1 : ℝ) / n else 0

/-- The number `V r = 2 r (n - r) / (n (n - 1))`. For `1 ≤ r ≤ n` it is the success probability of
passing over `r` candidates and then taking the first one who is best or worst so far. -/
private noncomputable def bestOrWorstValue (n r : ℕ) : ℝ := 2 * r * (n - r) / (n * (n - 1))

private theorem bestOrWorstProb_nonneg (n i r : ℕ) : 0 ≤ bestOrWorstProb n i r := by
  unfold bestOrWorstProb
  positivity

private theorem bestOrWorstProb_of_ne {r : ℕ} (h0 : r ≠ 0) (hi : r ≠ i) :
    bestOrWorstProb n i r = 0 := by
  simp [bestOrWorstProb, h0, hi]

private theorem bestOrWorstProb_of_eq {r : ℕ} (hi : i ≠ 0) (h : r = 0 ∨ r = i) :
    bestOrWorstProb n i r = (i + 1) / n := by
  rcases h with rfl | rfl <;> simp [bestOrWorstProb, hi, hi.symm]

/-- The first candidate is worth `V 1`. -/
private theorem bestOrWorstProb_zero_zero (hn : 2 ≤ n) :
    bestOrWorstProb n 0 0 = bestOrWorstValue n 1 := by
  have h1 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : n ≠ 1))
  simp only [bestOrWorstProb, bestOrWorstValue, ite_true]
  push_cast
  field_simp
  ring

private theorem bestOrWorstValue_nonneg {r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) :
    0 ≤ bestOrWorstValue n r := by
  have h1 : (r : ℝ) ≤ n := mod_cast hr
  have h2 : (2 : ℝ) ≤ n := mod_cast hn
  exact div_nonneg (mul_nonneg (by positivity) (by linarith))
    (mul_nonneg n.cast_nonneg (by linarith))

/-- Before time `⌊n/2⌋`, stopping is worth at most `V ⌊n/2⌋`. -/
private theorem bestOrWorstProb_le_half (hn : 2 ≤ n) (hi : i < n / 2) (r : ℕ) :
    bestOrWorstProb n i r ≤ bestOrWorstValue n (n / 2) := by
  have h1 : (i : ℝ) + 1 ≤ (n / 2 : ℕ) := by exact_mod_cast hi
  have h2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have h3 : (2 : ℝ) ≤ n := mod_cast hn
  have h4 : (1 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [bestOrWorstProb_zero_zero hn]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg (by linarith))
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (show (0 : ℝ) ≤ n - 1 - (n / 2 : ℕ) by linarith)]
    · rw [bestOrWorstProb_of_ne hr.ne' hr.ne']
      exact bestOrWorstValue_nonneg hn (by omega)
  · by_cases h : r = 0 ∨ r = i
    · rw [bestOrWorstProb_of_eq hi0.ne' h, bestOrWorstValue,
        div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
      have h5 : ((i : ℝ) + 1) * (n - 1) ≤ 2 * (n / 2 : ℕ) * (n - (n / 2 : ℕ)) :=
        (mul_le_mul_of_nonneg_right h1 (by linarith)).trans (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left h5 (n.cast_nonneg (α := ℝ))]
    · rw [bestOrWorstProb_of_ne (fun h0 ↦ h (.inl h0)) fun h0 ↦ h (.inr h0)]
      exact bestOrWorstValue_nonneg hn (by omega)

/-- From time `⌊n/2⌋` on, a candidate who is best or worst so far is worth at least the continuation
value. -/
private theorem bestOrWorstValue_le_bestOrWorstProb {r : ℕ} (hn : 2 ≤ n) (hi : n / 2 ≤ i)
    (h : r = 0 ∨ r = i) : bestOrWorstValue n (i + 1) ≤ bestOrWorstProb n i r := by
  have h1 : (n : ℝ) ≤ 2 * i + 1 := by exact_mod_cast (by omega : n ≤ 2 * i + 1)
  have h3 : (2 : ℝ) ≤ n := mod_cast hn
  rw [bestOrWorstProb_of_eq (by omega) h, bestOrWorstValue,
    div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  push_cast
  have h5 : 2 * ((i : ℝ) + 1) * (n - (i + 1)) ≤ (i + 1) * (n - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h5 (n.cast_nonneg (α := ℝ))]

/-- The backward recursion for the continuation values: the average over the uniform relative rank
of candidate `i + 1` of the larger of the reward and the continuation value there. -/
private theorem sum_max_bestOrWorstProb (hn : 2 ≤ n) (hi : i + 1 < n) :
    ((i : ℝ) + 2)⁻¹ * ∑ r ∈ Finset.range (i + 2),
      max (bestOrWorstProb n (i + 1) r) (bestOrWorstValue n (max (i + 1 + 1) (n / 2))) =
        bestOrWorstValue n (max (i + 1) (n / 2)) := by
  have hi0 : (i : ℝ) + 2 ≠ 0 := by positivity
  rcases lt_or_ge (i + 1) (n / 2) with h | h
  · rw [max_eq_right (show i + 1 + 1 ≤ n / 2 by omega), max_eq_right h.le,
      Finset.sum_congr rfl fun r _ ↦ max_eq_right (bestOrWorstProb_le_half hn h r),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
      inv_mul_cancel_left₀ hi0]
  · -- Only the ranks `0` and `i + 1` are worth more than the continuation value.
    have h0 := bestOrWorstValue_nonneg hn (show i + 1 + 1 ≤ n by omega)
    rw [max_eq_left (by omega : n / 2 ≤ i + 1 + 1), max_eq_left h, Finset.sum_range_succ,
      Finset.sum_range_succ', Finset.sum_congr rfl fun r hr ↦ (by
        rw [bestOrWorstProb_of_ne (by omega) (by have := Finset.mem_range.1 hr; omega),
          max_eq_right h0] : _ = bestOrWorstValue n (i + 1 + 1)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      max_eq_left (bestOrWorstValue_le_bestOrWorstProb hn h (.inl rfl)),
      max_eq_left (bestOrWorstValue_le_bestOrWorstProb hn h (.inr rfl)),
      bestOrWorstProb_of_eq (by omega) (.inl rfl), bestOrWorstProb_of_eq (by omega) (.inr rfl)]
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : n ≠ 1))
    simp only [bestOrWorstValue]
    push_cast
    field_simp
    ring

/-- At the last candidate there is nothing to wait for. -/
private theorem bestOrWorstValue_le_bestOrWorstProb_last (hn : 2 ≤ n) (r : ℕ) :
    bestOrWorstValue n (max (n - 1 + 1) (n / 2)) ≤ bestOrWorstProb n (n - 1) r := by
  refine le_of_eq_of_le ?_ (bestOrWorstProb_nonneg n (n - 1) r)
  rw [max_eq_left (by omega), Nat.sub_add_cancel (by omega), bestOrWorstValue, sub_self, mul_zero,
    zero_div]

/-- The value of the problem from its first step. -/
private theorem max_bestOrWorstProb_zero (hn : 2 ≤ n) :
    max (bestOrWorstProb n 0 0) (bestOrWorstValue n (max (0 + 1) (n / 2))) =
      bestOrWorstValue n (n / 2) := by
  rw [max_eq_right (show 0 + 1 ≤ n / 2 by omega),
    max_eq_right (bestOrWorstProb_le_half hn (by omega) 0)]

/-- The binomial quotients in the conditional law of the final rank, for the best and for the worst
candidate. -/
private theorem choose_div_add_eq_bestOrWorstProb {r : ℕ} (hi : i < n) (hr : r ≤ i) :
    (Nat.choose 0 r * (n - 1 - 0).choose (i - r) / n.choose (i + 1) +
      (n - 1).choose r * (n - 1 - (n - 1)).choose (i - r) / n.choose (i + 1) : ℝ) =
        bestOrWorstProb n i r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hq : (k.choose i / (k + 1).choose (i + 1) : ℝ) = (i + 1) / (k + 1 : ℕ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne') (by positivity)]
    exact_mod_cast (mul_comm _ _).trans
      ((Nat.add_one_mul_choose_eq k i).trans (mul_comm _ _))
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, bestOrWorstProb, ← hq]
  congr 1
  · rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · simp [h.ne', Nat.choose_eq_zero_of_lt h]
  · rcases hr.eq_or_lt with rfl | h
    · simp
    · simp [h.ne, Nat.choose_eq_zero_of_lt (Nat.sub_pos_of_lt h)]

/-- The conditional probability that candidate `i` is the best or the worst of all, given the
relative ranks up to time `i`. -/
private theorem condExp_bestOrWorstReward (hR : ∀ j, Measurable (R j)) (h : IsRelativeRanks μ n R)
    (hn : 2 ≤ n) (hi : i < n) :
    μ[bestOrWorstReward n R i | rankFiltration R hR i] =ᵐ[μ]
      fun ω ↦ bestOrWorstProb n i (R i ω) := by
  have := h.isProbabilityMeasure
  have hint (m : ℕ) :
      Integrable ({ω | rankAfter R i (n - 1 - i) ω = m}.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator
      ((rankFiltration R hR).le _ _ (measurable_rankAfter hR i _ (measurableSet_singleton m)))
  rw [bestOrWorstReward_of_lt hn hi]
  filter_upwards [condExp_add (hint 0) (hint (n - 1)) (rankFiltration R hR i),
    condExp_indicator_rankAfter_eq (l := 0) hR h (show 0 < n by omega) hi,
    condExp_indicator_rankAfter_eq (l := 0) hR h (show n - 1 < n by omega) hi,
    h.ae_rank_le (hR _).aemeasurable hi] with ω hadd h0 h1 hle
  simp only [rankAfter_zero, add_zero] at h0 h1
  rw [hadd, Pi.add_apply, h0, h1, choose_div_add_eq_bestOrWorstProb hi hle]

/-! ### The solution for relative ranks -/

/-- The value `V ⌊n/2⌋` written with a natural number subtraction. -/
private theorem bestOrWorstValue_half (n : ℕ) :
    bestOrWorstValue n (n / 2) =
      2 * ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1)) := by
  rw [bestOrWorstValue, Nat.cast_sub (Nat.div_le_self n 2)]

/-- **The optimal rule of the best-or-worst problem.** For relative ranks of `n ≥ 2` candidates in
uniformly random order, passing over the first `⌊n/2⌋` candidates and then taking the first one who
is best or worst so far selects the best or the worst candidate with probability
`2 ⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`.

See Bayón et al., *The best-or-worst and the postdoc problems*, §4. -/
theorem integral_stoppedValue_bestOrWorstRule (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hn : 2 ≤ n) :
    ∫ ω, stoppedValue (bestOrWorstReward n R) (bestOrWorstRule n R) ω ∂μ =
      2 * ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1)) := by
  have := h.isProbabilityMeasure
  rw [← bestOrWorstValue_half, ← max_bestOrWorstProb_zero hn]
  refine h.integral_stoppedValue_eq (w := fun k ↦ bestOrWorstValue n (max (k + 1) (n / 2))) hR
    (by omega) (fun i _ ↦ integrable_bestOrWorstReward hR i)
    (fun i hi ↦ condExp_bestOrWorstReward hR h hn hi) (fun i hi ↦ sum_max_bestOrWorstProb hn hi)
    (fun r _ ↦ bestOrWorstValue_le_bestOrWorstProb_last hn r) (isStoppingTime_bestOrWorstRule hR)
    (bestOrWorstRule_le n R) (fun k hk ω hτ ↦ ?_) fun k hk ω hτ ↦ ?_
  · -- The rule stops before the last candidate only at one who is best or worst so far.
    obtain ⟨⟨hk2, -⟩, hRk, -⟩ := bestOrWorstRule_eq_iff.1 hτ
    rw [max_eq_left (by omega)]
    exact bestOrWorstValue_le_bestOrWorstProb hn hk2 (hRk hk)
  · rcases lt_or_ge k (n / 2) with hk2 | hk2
    · rw [max_eq_right (by omega)]
      exact bestOrWorstProb_le_half hn hk2 _
    · obtain ⟨h0, h1⟩ := rank_ne_of_lt_bestOrWorstRule hk2 hτ
      rw [bestOrWorstProb_of_ne h0 h1]
      exact bestOrWorstValue_nonneg hn (by omega)

/-- **The value of the best-or-worst problem.** For relative ranks of `n ≥ 2` candidates in
uniformly random order, the greatest probability of selecting the best or the worst candidate, over
stopping times of the rank filtration that stop at one of the candidates, is
`2 ⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`.

See Bayón et al., *The best-or-worst and the postdoc problems*, Theorems 1 and 2. -/
theorem isGreatest_integral_stoppedValue_bestOrWorstReward (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hn : 2 ≤ n) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime (rankFiltration R hR) τ ∧
      (∀ ω, τ ω < n) ∧ ∫ ω, stoppedValue (bestOrWorstReward n R) τ ω ∂μ = x}
      (2 * ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1))) := by
  have := h.isProbabilityMeasure
  rw [← bestOrWorstValue_half, ← max_bestOrWorstProb_zero hn]
  exact h.isGreatest_integral_stoppedValue
    (w := fun k ↦ bestOrWorstValue n (max (k + 1) (n / 2))) hR
    (by omega) (fun i _ ↦ integrable_bestOrWorstReward hR i)
    (fun i hi ↦ condExp_bestOrWorstReward hR h hn hi) (fun i hi ↦ sum_max_bestOrWorstProb hn hi)
    fun r _ ↦ bestOrWorstValue_le_bestOrWorstProb_last hn r

/-! ### The solution for independent, identically distributed qualities -/

section CountAbove

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {X : ℕ → Ω → α}

/-- For independent, identically distributed qualities whose law has no atoms, the reward of the
best-or-worst problem at a stopping time is almost surely the indicator that the selected candidate
has the largest or the smallest of the `n` qualities. -/
private theorem stoppedValue_bestOrWorstReward_countAbove_ae_eq
    (hind : iIndepFun (fun i : Fin n ↦ X i) μ) (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ)
    (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) (τ : Ω → WithTop ℕ) :
    stoppedValue (bestOrWorstReward n fun j ↦ countAbove X (Finset.range j) j) τ =ᵐ[μ]
      stoppedValue (fun i ω ↦ if i < n ∧ ((∀ j < n, X j ω ≤ X i ω) ∨ ∀ j < n, X i ω ≤ X j ω)
        then (1 : ℝ) else 0) τ := by
  filter_upwards [ae_forall_rankAfter_countAbove_eq hind hid hcont,
    ae_injOn_Iio_of_identDistrib hind hid hcont] with ω hω hinj
  rw [← Finset.coe_range] at hinj
  simp only [stoppedValue, bestOrWorstReward_def, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply]
  refine if_congr (and_congr_right fun hi ↦ ?_) rfl rfl
  have hworst := countAbove_eq_card_sub_one_iff hinj (Finset.mem_range.2 hi)
  rw [Finset.card_range] at hworst
  rw [hω _ hi, countAbove_eq_zero_iff, hworst]
  simp only [Finset.mem_range]

/-- **The value of the best-or-worst problem.** Let `X 0, …, X (n - 1)`, with `n ≥ 2`, be
measurable, independent, identically distributed qualities whose law has no atoms, observed through
their relative ranks. The greatest probability of selecting a candidate of largest or of smallest
quality, over stopping times of the filtration of the relative ranks that stop at one of the
candidates, is `2 ⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`.

See Bayón et al., *The best-or-worst and the postdoc problems*, Theorems 1 and 2. -/
theorem isGreatest_integral_stoppedValue_bestOrWorstReward_countAbove
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun (fun i : Fin n ↦ X i) μ)
    (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ) (hcont : ∀ x, μ {ω | X 0 ω = x} = 0)
    (hn : 2 ≤ n) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ,
      IsStoppingTime (rankFiltration (fun i ↦ countAbove X (Finset.range i) i)
        fun i ↦ measurable_countAbove hX _ _) τ ∧ (∀ ω, τ ω < n) ∧
      ∫ ω, stoppedValue (fun i ω ↦
        if i < n ∧ ((∀ j < n, X j ω ≤ X i ω) ∨ ∀ j < n, X i ω ≤ X j ω)
          then (1 : ℝ) else 0) τ ω ∂μ = x}
      (2 * ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1))) := by
  simpa only [integral_congr_ae
      (stoppedValue_bestOrWorstReward_countAbove_ae_eq hind hid hcont _)]
    using isGreatest_integral_stoppedValue_bestOrWorstReward
      (fun i ↦ measurable_countAbove hX _ _) (isRelativeRanks_countAbove hX hind hid hcont) hn

/-- **The optimal rule of the best-or-worst problem.** Under the hypotheses of
`TauCeti.isGreatest_integral_stoppedValue_bestOrWorstReward_countAbove`, the greatest probability is
attained by passing over the first `⌊n/2⌋` candidates and then taking the first one who is best or
worst so far. -/
theorem integral_stoppedValue_bestOrWorstRule_countAbove (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i : Fin n ↦ X i) μ) (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ)
    (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) (hn : 2 ≤ n) :
    ∫ ω, stoppedValue (fun i ω ↦
        if i < n ∧ ((∀ j < n, X j ω ≤ X i ω) ∨ ∀ j < n, X i ω ≤ X j ω) then (1 : ℝ) else 0)
      (bestOrWorstRule n fun i ↦ countAbove X (Finset.range i) i) ω ∂μ =
      2 * ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1)) := by
  rw [← integral_congr_ae (stoppedValue_bestOrWorstReward_countAbove_ae_eq hind hid hcont _)]
  exact integral_stoppedValue_bestOrWorstRule (fun i ↦ measurable_countAbove hX _ _)
    (isRelativeRanks_countAbove hX hind hid hcont) hn

end CountAbove

end TauCeti
