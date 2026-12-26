/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.OptimalStopping.Secretary.FinalRank
import TauCeti.Probability.Martingale.OptionalSampling
import TauCeti.Probability.OptimalStopping.IndependentReward
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# The postdoc problem

The *postdoc problem* is the variant of the secretary problem in which the goal is to select the
second best of `n` candidates. The candidates arrive in uniformly random order and only their
relative ranks are observed. This file solves it for every `n ≥ 2`: the optimal probability of
success is
$$\frac{\lfloor n/2 \rfloor \, (n - \lfloor n/2 \rfloor)}{n (n - 1)},$$
and it is attained by passing over the first `⌊n/2⌋` candidates and then taking the first one who is
second best so far.

The reward for stopping at candidate `i` depends on later arrivals. Given the relative ranks up to
time `i`, candidate `i` is second best in the end with probability
`(i + 1) (n - 1 - i) / (n (n - 1))` if it is best so far, `(i + 1) i / (n (n - 1))` if it is second
best so far, and `0` otherwise (`TauCeti.condExp_indicator_rankAfter_eq` with `m = 1`). These
conditional probabilities are independent rewards, so the problem reduces to a recursion for the
continuation values (`TauCeti.snellEnvelope_ae_eq_max_of_indep`). With
`V r = r (n - r) / (n (n - 1))`, the continuation value at time `i < n - 1` is
`V (max (i + 1) ⌊n/2⌋)`. For `⌊n/2⌋ ≤ i` a candidate who is best so far is worth exactly the
continuation value, so passing over it loses nothing.

## Main definitions

* `TauCeti.postdocReward n R`: the indicator that candidate `i < n` is the second best of all.
* `TauCeti.postdocReward_of_le`, `TauCeti.postdocReward_of_lt`: the reward is `0` for `i ≥ n`, and
  for `i < n` it is the indicator that candidate `i` is the second best of all.
* `TauCeti.postdocReward_apply_eq_one_iff`, `TauCeti.postdocReward_apply_eq_zero_iff`: stopping at
  `i` wins exactly when `i < n` and candidate `i` is the second best of all, and loses otherwise.
* `TauCeti.postdocRule n R`: the first candidate `i ≥ ⌊n/2⌋` with `R i = 1`, and the last candidate
  if there is none.
* `TauCeti.le_postdocRule`, `TauCeti.postdocRule_le`, `TauCeti.postdocRule_eq_iff`: the rule stops
  at a time in `[⌊n/2⌋, n - 1]`, and it stops at a given `k` in this range exactly when no candidate
  in `[⌊n/2⌋, k)` is second best so far and candidate `k` is, unless `k = n - 1`.

## Main results

* `TauCeti.integral_stoppedValue_postdocRule` and
  `TauCeti.isGreatest_integral_stoppedValue_postdocReward`: for relative ranks of `n ≥ 2` candidates
  in uniformly random order, the rule attains the value above, and this is the greatest probability
  of selecting the second best candidate.
* `TauCeti.integral_stoppedValue_postdocRule_countAbove` and
  `TauCeti.isGreatest_integral_stoppedValue_postdocReward_countAbove`: the same for the relative
  ranks of independent, identically distributed qualities without atoms.

## References

* R. J. Vanderbei, *The postdoc variant of the secretary problem*, preprint (2011), Theorems 1
  and 2.
* L. Bayón, P. Fortuny Ayuso, J. M. Grau, A. M. Oller-Marcén, M. M. Ruiz, *The best-or-worst and the
  postdoc problems*, arXiv:1706.07185v1 (2017), §5, Theorem 7.

Both papers report that the problem was also solved by J. S. Rose (1982).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {R : ℕ → Ω → ℕ} {n i : ℕ}

/-- The reward of the postdoc problem: the indicator that `i < n` and exactly one of the `n`
candidates is better than candidate `i`, that is, that candidate `i` is the second best of all. -/
noncomputable def postdocReward (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) : Ω → ℝ :=
  {ω | i < n ∧ rankAfter R i (n - 1 - i) ω = 1}.indicator 1

/-- The optimal rule of the postdoc problem: the first candidate `i ≥ ⌊n/2⌋` who is second best so
far (`R i = 1`), and the last candidate `n - 1` if there is none. -/
noncomputable def postdocRule (n : ℕ) (R : ℕ → Ω → ℕ) : Ω → WithTop ℕ :=
  fun ω ↦ (Function.hittingBtwn (R · ω) {1} (n / 2) (n - 1) : ℕ)

/-- The reward of the postdoc problem as an indicator. -/
theorem postdocReward_def (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) :
    postdocReward n R i = {ω | i < n ∧ rankAfter R i (n - 1 - i) ω = 1}.indicator 1 :=
  (rfl)

/-- There is no reward for stopping after the last candidate, that is, at a time `i ≥ n`. -/
@[simp]
theorem postdocReward_of_le (h : n ≤ i) : postdocReward n R i = 0 := by
  ext ω
  simp [postdocReward_def, h.not_gt]

/-- Stopping at `i` wins exactly when `i < n` and candidate `i` is the second best of all. -/
@[simp]
theorem postdocReward_apply_eq_one_iff {ω : Ω} :
    postdocReward n R i ω = 1 ↔ i < n ∧ rankAfter R i (n - 1 - i) ω = 1 := by
  simp [postdocReward_def, Set.indicator_apply]

/-- Stopping at `i` loses exactly when `i ≥ n` or candidate `i` is not the second best of all. -/
@[simp]
theorem postdocReward_apply_eq_zero_iff {ω : Ω} :
    postdocReward n R i ω = 0 ↔ (i < n → rankAfter R i (n - 1 - i) ω ≠ 1) := by
  simp [postdocReward_def, Set.indicator_apply]

/-- The reward takes only the values `0` and `1`. -/
theorem postdocReward_apply_eq_zero_or_eq_one (ω : Ω) :
    postdocReward n R i ω = 0 ∨ postdocReward n R i ω = 1 := by
  rw [postdocReward_def]
  exact Set.indicator_eq_zero_or_self _ _ ω

/-- For a candidate `i < n`, the last one included, the reward is the indicator that candidate `i`
is the second best of all. -/
theorem postdocReward_of_lt (h : i < n) :
    postdocReward n R i = {ω | rankAfter R i (n - 1 - i) ω = 1}.indicator 1 := by
  simp [postdocReward_def, h]

/-- The rule of the postdoc problem unfolded as a hitting time. -/
theorem postdocRule_apply (n : ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    postdocRule n R ω = (Function.hittingBtwn (R · ω) {1} (n / 2) (n - 1) : ℕ) :=
  (rfl)

/-- The rule of the postdoc problem stops at the last candidate at the latest. -/
theorem postdocRule_le (n : ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) : postdocRule n R ω ≤ (n - 1 : ℕ) := by
  rw [postdocRule_apply, Nat.cast_le]
  exact Function.hittingBtwn_le _ _ _ _

/-- The rule of the postdoc problem passes over the first `⌊n/2⌋` candidates. -/
theorem le_postdocRule (n : ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    ((n / 2 : ℕ) : WithTop ℕ) ≤ postdocRule n R ω := by
  rw [postdocRule_apply, Nat.cast_le]
  exact Function.start_le_hittingBtwn (by omega)

/-- The rule of the postdoc problem stops at `k` exactly when `⌊n/2⌋ ≤ k ≤ n - 1`, candidate `k` is
second best so far unless `k` is the last candidate `n - 1`, and no candidate `j` with
`⌊n/2⌋ ≤ j < k` is second best so far. -/
theorem postdocRule_eq_iff {k : ℕ} {ω : Ω} :
    postdocRule n R ω = (k : WithTop ℕ) ↔ k ∈ Set.Icc (n / 2) (n - 1) ∧
      (k < n - 1 → R k ω = 1) ∧ ∀ j ∈ Set.Ico (n / 2) k, R j ω ≠ 1 := by
  simp only [postdocRule_apply, Nat.cast_inj,
    Function.hittingBtwn_eq_iff (show n / 2 ≤ n - 1 by omega), Set.mem_singleton_iff, ne_eq]

/-- A candidate `i ≥ ⌊n/2⌋` whom the rule of the postdoc problem passes over is not second best so
far. -/
theorem rank_ne_one_of_lt_postdocRule {ω : Ω} (hi : n / 2 ≤ i)
    (h : (i : WithTop ℕ) < postdocRule n R ω) : R i ω ≠ 1 := by
  rw [postdocRule_apply, Nat.cast_lt] at h
  exact Function.notMem_of_lt_hittingBtwn hi h

/-- For measurable relative ranks, the rule of the postdoc problem is a stopping time of the rank
filtration. -/
theorem isStoppingTime_postdocRule (hR : ∀ i, Measurable (R i)) :
    IsStoppingTime (rankFiltration R hR) (postdocRule n R) :=
  Adapted.isStoppingTime_hittingBtwn (fun _ ↦ measurable_rankFiltration hR le_rfl)
    (measurableSet_singleton 1)

/-- For measurable relative ranks, the reward of the postdoc problem is measurable. -/
theorem measurable_postdocReward (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    Measurable (postdocReward n R i) := by
  rw [postdocReward_def, Set.ofPred_and]
  exact measurable_one.indicator ((MeasurableSet.const _).inter
    ((rankFiltration R hR).le _ _ (measurable_rankAfter hR i _ (measurableSet_singleton 1))))

/-- For measurable relative ranks, the reward of the postdoc problem is integrable for a finite
measure. -/
theorem integrable_postdocReward [IsFiniteMeasure μ] (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    Integrable (postdocReward n R i) μ := by
  refine .of_bound (measurable_postdocReward hR i).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rcases postdocReward_apply_eq_zero_or_eq_one (n := n) (R := R) (i := i) ω with h | h <;> simp [h]

/-! ### The adapted reward and the continuation values -/

/-- For `r ≤ i < n`, the conditional probability that candidate `i` is the second best of all, given
that its relative rank is `r`. -/
private noncomputable def postdocProb (n i r : ℕ) : ℝ :=
  (if r = 0 then (i + 1 : ℝ) * (n - 1 - i) else if r = 1 then (i + 1 : ℝ) * i else 0) /
    (n * (n - 1))

/-- The number `V r = r (n - r) / (n (n - 1))`. For `1 ≤ r ≤ n` it is the success probability of
passing over `r` candidates and then taking the first one who is second best so far. -/
private noncomputable def postdocValue (n r : ℕ) : ℝ := r * (n - r) / (n * (n - 1))

/-- If candidate `i` is best so far, stopping there is worth `V (i + 1)`. -/
private theorem postdocProb_zero (n i : ℕ) : postdocProb n i 0 = postdocValue n (i + 1) := by
  simp only [postdocProb, postdocValue, ite_true]
  push_cast
  ring

private theorem postdocProb_of_two_le {r : ℕ} (hr : 2 ≤ r) : postdocProb n i r = 0 := by
  simp [postdocProb, show r ≠ 0 by omega, show r ≠ 1 by omega]

private theorem postdocValue_nonneg {r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) : 0 ≤ postdocValue n r := by
  have h1 : (r : ℝ) ≤ n := mod_cast hr
  have h2 : (2 : ℝ) ≤ n := mod_cast hn
  exact div_nonneg (mul_nonneg r.cast_nonneg (by linarith)) (mul_nonneg n.cast_nonneg (by linarith))

private theorem postdocProb_nonneg (hn : 2 ≤ n) (hi : i < n) (r : ℕ) : 0 ≤ postdocProb n i r := by
  match r with
  | 0 => exact (postdocValue_nonneg hn hi).trans_eq (postdocProb_zero n i).symm
  | 1 =>
    have h2 : (2 : ℝ) ≤ n := mod_cast hn
    simp only [postdocProb, one_ne_zero, ite_false, ite_true]
    exact div_nonneg (by positivity) (mul_nonneg n.cast_nonneg (by linarith))
  | r + 2 => rw [postdocProb_of_two_le (by omega)]

/-- Among the numbers `V r` with `r ≤ ⌊n/2⌋`, the greatest is `V ⌊n/2⌋`. -/
private theorem postdocValue_le_half {r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2) :
    postdocValue n r ≤ postdocValue n (n / 2) := by
  have h1 : (r : ℝ) ≤ (n / 2 : ℕ) := mod_cast hr
  have h2 : (r : ℝ) + (n / 2 : ℕ) ≤ n := by exact_mod_cast (by omega : r + n / 2 ≤ n)
  have h3 : (2 : ℝ) ≤ n := mod_cast hn
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- Before time `⌊n/2⌋`, stopping is worth at most `V ⌊n/2⌋`. -/
private theorem postdocProb_le_half (hn : 2 ≤ n) (hi : i < n / 2) (r : ℕ) :
    postdocProb n i r ≤ postdocValue n (n / 2) := by
  match r with
  | 0 => exact (postdocProb_zero n i).trans_le (postdocValue_le_half hn hi)
  | 1 =>
    refine le_trans ?_ (postdocValue_le_half hn hi)
    have h1 : (i : ℝ) + 1 + i ≤ n := by exact_mod_cast (by omega : i + 1 + i ≤ n)
    have h3 : (2 : ℝ) ≤ n := mod_cast hn
    simp only [postdocProb, postdocValue, one_ne_zero, ite_false, ite_true]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg (by linarith))
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  | r + 2 =>
    rw [postdocProb_of_two_le (by omega)]
    exact postdocValue_nonneg hn (by omega)

/-- From time `⌊n/2⌋` on, a candidate who is second best so far is worth at least the continuation
value. -/
private theorem postdocValue_le_postdocProb_one (hn : 2 ≤ n) (hi : n / 2 ≤ i) :
    postdocValue n (i + 1) ≤ postdocProb n i 1 := by
  have h1 : (n : ℝ) ≤ i + 1 + i := by exact_mod_cast (by omega : n ≤ i + 1 + i)
  have h3 : (2 : ℝ) ≤ n := mod_cast hn
  simp only [postdocProb, postdocValue, one_ne_zero, ite_false, ite_true]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg (by linarith))
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The backward recursion for the continuation values: the average over the uniform relative rank
of candidate `i + 1` of the larger of the reward and the continuation value there. -/
private theorem sum_max_postdocProb (hn : 2 ≤ n) (hi : i + 1 < n) :
    (((i + 1 : ℕ) : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (i + 1 + 1),
      max (postdocProb n (i + 1) r) (postdocValue n (max (i + 1 + 1) (n / 2))) =
        postdocValue n (max (i + 1) (n / 2)) := by
  have h0 := postdocValue_nonneg hn (show max (i + 1 + 1) (n / 2) ≤ n by omega)
  have hi0 : ((i + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rcases lt_or_ge (i + 1) (n / 2) with h | h
  · rw [max_eq_right (show i + 1 + 1 ≤ n / 2 by omega), max_eq_right h.le,
      Finset.sum_congr rfl fun r _ ↦ max_eq_right (postdocProb_le_half hn h r), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add_one (i + 1), inv_mul_cancel_left₀ hi0]
  · rw [max_eq_left (by omega : n / 2 ≤ i + 1 + 1)] at h0 ⊢
    rw [max_eq_left h, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_congr rfl fun r _ ↦ (by
        rw [postdocProb_of_two_le (by omega), max_eq_right h0] : _ = postdocValue n (i + 1 + 1)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add,
      max_eq_left (postdocValue_le_postdocProb_one hn h), postdocProb_zero, max_self]
    simp only [postdocProb, postdocValue, one_ne_zero, ite_false, ite_true]
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : n ≠ 1))
    push_cast at hi0 ⊢
    field_simp
    ring

/-- The two binomial quotients in the conditional law of the final rank for the second best
candidate. -/
private theorem choose_div_eq_postdocProb {r : ℕ} (hi : i < n) (hn : 2 ≤ n) (hr : r ≤ i) :
    (Nat.choose 1 r * (n - 1 - 1).choose (i - r) / n.choose (i + 1) : ℝ) = postdocProb n i r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hc : ((k + 2).choose (i + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne'
  have h1 : ((k + 2 : ℕ) : ℝ) * ((k + 1).choose i) = (k + 2).choose (i + 1) * (i + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + 1) i
  have hk : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
    rw [Nat.cast_add_one (k + 1), add_sub_cancel_right]
    positivity
  rw [show k + 2 - 1 - 1 = k by omega]
  match r with
  | 0 =>
    have h2 : (k.choose i : ℝ) * (k + 1) = (k + 1).choose i * (k + 1 - i) := by
      have := Nat.choose_mul_succ_eq k i
      rw [← Nat.cast_add_one, ← Nat.cast_sub (by omega)]
      exact_mod_cast this
    simp only [postdocProb, ite_true, Nat.choose_zero_right, Nat.sub_zero]
    rw [div_eq_div_iff hc hk]
    push_cast at h1 ⊢
    linear_combination (k + 2 : ℝ) * h2 + (k + 1 - i : ℝ) * h1
  | 1 =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have h2 : ((k + 1 : ℕ) : ℝ) * (k.choose j) = (k + 1).choose (j + 1) * (j + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k j
    simp only [postdocProb, one_ne_zero, ite_false, ite_true, Nat.choose_self, Nat.add_sub_cancel]
    rw [div_eq_div_iff hc hk]
    push_cast at h1 h2 ⊢
    linear_combination (k + 2 : ℝ) * h2 + (j + 1 : ℝ) * h1
  | r + 2 => simp [postdocProb_of_two_le, Nat.choose_eq_zero_of_lt (show 1 < r + 2 by omega)]

/-- The conditional probability that candidate `i` is the second best of all, given the relative
ranks up to time `i`. -/
private theorem condExp_postdocReward (hR : ∀ j, Measurable (R j)) (h : IsRelativeRanks μ n R)
    (hn : 2 ≤ n) (hi : i < n) :
    μ[postdocReward n R i | rankFiltration R hR i] =ᵐ[μ] fun ω ↦ postdocProb n i (R i ω) := by
  rw [postdocReward_of_lt hi]
  filter_upwards [condExp_indicator_rankAfter_eq (l := 0) hR h (show 1 < n by omega) hi,
    h.ae_rank_le (hR _).aemeasurable hi] with ω hω hle
  simpa only [rankAfter_zero, add_zero, choose_div_eq_postdocProb hi hn hle] using hω

/-! ### The solution for relative ranks -/

/-- At every bounded stopping time, the probability of selecting the second best candidate is the
expected value of its conditional probability given the relative ranks. -/
private theorem integral_stoppedValue_postdocReward (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hn : 2 ≤ n) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime (rankFiltration R hR) τ) (hτn : ∀ ω, τ ω ≤ (n - 1 : ℕ)) :
    ∫ ω, stoppedValue (postdocReward n R) τ ω ∂μ =
      ∫ ω, stoppedValue (fun i ω ↦ postdocProb n i (R i ω)) τ ω ∂μ := by
  have := h.isProbabilityMeasure
  exact hτ.integral_stoppedValue_eq_of_condExp_ae_eq hτn
    (fun i _ ↦ integrable_postdocReward hR i)
    fun i hi ↦ condExp_postdocReward hR h hn (by omega)

/-- The conditional probabilities are independent rewards, to which the results on independent
rewards apply with the continuation values `V (max (i + 1) ⌊n/2⌋)`. -/
private theorem postdocProb_independentReward (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hn : 2 ≤ n) :
    (∀ k, StronglyMeasurable[rankFiltration R hR k] fun ω ↦ postdocProb n k (R k ω)) ∧
    (∀ k ≤ n - 1, Integrable (fun ω ↦ postdocProb n k (R k ω)) μ) ∧
    (∀ k < n - 1, Indep (MeasurableSpace.comap (fun ω ↦ postdocProb n (k + 1) (R (k + 1) ω))
      inferInstance) (rankFiltration R hR k) μ) ∧
    (∀ k < n - 1, ∫ ω, max (postdocProb n (k + 1) (R (k + 1) ω))
      (postdocValue n (max (k + 1 + 1) (n / 2))) ∂μ = postdocValue n (max (k + 1) (n / 2))) ∧
    (∀ r, postdocValue n (max (n - 1 + 1) (n / 2)) ≤ postdocProb n (n - 1) r) ∧
    ∫ ω, max (postdocProb n 0 (R 0 ω)) (postdocValue n (max (0 + 1) (n / 2))) ∂μ =
      postdocValue n (n / 2) := by
  have := h.isProbabilityMeasure
  have hmeas (k : ℕ) : Measurable (postdocProb n k) := measurable_of_countable _
  refine ⟨fun k ↦ ((hmeas k).comp (measurable_rankFiltration hR le_rfl)).stronglyMeasurable,
    fun k hk ↦ integrable_condExp.congr (condExp_postdocReward hR h hn (by omega)), fun k hk ↦ ?_,
    fun k hk ↦ ?_, fun r ↦ ?_, ?_⟩
  · refine indep_of_indep_of_le_left (h.indep_comap_rankFiltration hR k.lt_succ_self (by omega)) ?_
    exact ((hmeas (k + 1)).comp (comap_measurable (R (k + 1)))).comap_le
  · rw [h.integral_comp_rank (hR _).aemeasurable (show k + 1 < n by omega)
      (fun r ↦ max (postdocProb n (k + 1) r)
        (postdocValue n (max (k + 1 + 1) (n / 2)))), smul_eq_mul]
    exact sum_max_postdocProb hn (by omega)
  · refine le_of_eq_of_le ?_ (postdocProb_nonneg hn (by omega) r)
    rw [max_eq_left (by omega), Nat.sub_add_cancel (by omega), postdocValue, sub_self, mul_zero,
      zero_div]
  · rw [h.integral_comp_rank (hR _).aemeasurable (show 0 < n by omega)
      (fun r ↦ max (postdocProb n 0 r) (postdocValue n (max (0 + 1) (n / 2))))]
    simp [postdocProb_zero, max_eq_right (show 1 ≤ n / 2 by omega),
      postdocValue_le_half hn (show 1 ≤ n / 2 by omega)]

/-- The value `V ⌊n/2⌋` written with a natural number subtraction. -/
private theorem postdocValue_half (n : ℕ) :
    postdocValue n (n / 2) = ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1)) := by
  rw [postdocValue, Nat.cast_sub (Nat.div_le_self n 2)]

/-- **The optimal rule of the postdoc problem.** For relative ranks of `n ≥ 2` candidates in
uniformly random order, passing over the first `⌊n/2⌋` candidates and then taking the first one who
is second best so far selects the second best candidate with probability
`⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`.

See Vanderbei, *The postdoc variant of the secretary problem*, the strategy after Theorem 2. -/
theorem integral_stoppedValue_postdocRule (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hn : 2 ≤ n) :
    ∫ ω, stoppedValue (postdocReward n R) (postdocRule n R) ω ∂μ =
      ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1)) := by
  have := h.isProbabilityMeasure
  obtain ⟨hZ, hint, hind, hw, hwN, hval⟩ := postdocProb_independentReward hR h hn
  rw [integral_stoppedValue_postdocReward hR h hn (isStoppingTime_postdocRule hR)
    (postdocRule_le n R), ← postdocValue_half, ← hval]
  refine integral_stoppedValue_eq_of_indep (w := fun k ↦ postdocValue n (max (k + 1) (n / 2)))
    (fun k _ ↦ (hZ k).measurable.mono ((rankFiltration R hR).le k) le_rfl) hint hind hw
    (ae_of_all _ fun ω ↦ hwN _) (isStoppingTime_postdocRule hR) (postdocRule_le n R)
    (fun k hk ↦ ae_of_all _ fun ω hτ ↦ ?_) fun k hk ↦ ae_of_all _ fun ω hτ ↦ ?_
  · obtain ⟨⟨hk2, -⟩, hR1, -⟩ := postdocRule_eq_iff.1 hτ
    rcases hk.lt_or_eq with hk | rfl
    · -- The rule stops before the last candidate only at a candidate who is second best so far.
      rw [max_eq_left (by omega), show R k ω = 1 from hR1 hk]
      exact postdocValue_le_postdocProb_one hn hk2
    · exact hwN _
  · rcases lt_or_ge k (n / 2) with hk2 | hk2
    · rw [max_eq_right (by omega)]
      exact postdocProb_le_half hn hk2 _
    · have hR1 : R k ω ≠ 1 := rank_ne_one_of_lt_postdocRule hk2 hτ
      rw [max_eq_left (by omega)]
      rcases Nat.eq_zero_or_pos (R k ω) with h0 | h0
      · rw [h0, postdocProb_zero]
      · rw [postdocProb_of_two_le (by omega)]
        exact postdocValue_nonneg hn (by omega)

/-- **The value of the postdoc problem.** For relative ranks of `n ≥ 2` candidates in uniformly
random order, the greatest probability of selecting the second best candidate, over stopping times
of the rank filtration that stop at one of the candidates, is `⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`.

See Vanderbei, *The postdoc variant of the secretary problem*, Theorems 1 and 2. -/
theorem isGreatest_integral_stoppedValue_postdocReward (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hn : 2 ≤ n) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime (rankFiltration R hR) τ ∧
      (∀ ω, τ ω < n) ∧ ∫ ω, stoppedValue (postdocReward n R) τ ω ∂μ = x}
      (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1))) := by
  have := h.isProbabilityMeasure
  refine ⟨⟨postdocRule n R, isStoppingTime_postdocRule hR, fun ω ↦ (postdocRule_le n R ω).trans_lt
    (by exact_mod_cast (by omega : n - 1 < n)), integral_stoppedValue_postdocRule hR h hn⟩, ?_⟩
  rintro _ ⟨τ, hτ, hτn, rfl⟩
  have hτn' (ω : Ω) : τ ω ≤ (n - 1 : ℕ) := by
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hτn ω).ne_top
    have := hτn ω
    rw [← hk, ← Nat.cast_withTop] at this ⊢
    exact Nat.cast_le.2 (Nat.le_sub_one_of_lt (Nat.cast_lt.1 this))
  obtain ⟨hZ, hint, hind, hw, hwN, hval⟩ := postdocProb_independentReward hR h hn
  rw [integral_stoppedValue_postdocReward hR h hn hτ hτn', ← postdocValue_half, ← hval]
  exact (isGreatest_integral_stoppedValue_of_indep
    (w := fun k ↦ postdocValue n (max (k + 1) (n / 2))) (fun k _ ↦ hZ k) hint hind hw
    (ae_of_all _ fun ω ↦ hwN _)).2 ⟨τ, hτ, hτn', rfl⟩

/-! ### The solution for independent, identically distributed qualities -/

section CountAbove

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {X : ℕ → Ω → α}

/-- For independent, identically distributed qualities whose law has no atoms, the reward of the
postdoc problem at a stopping time is almost surely the indicator that exactly one of the `n`
candidates is better than the selected one. -/
private theorem stoppedValue_postdocReward_countAbove_ae_eq
    (hind : iIndepFun (fun i : Fin n ↦ X i) μ) (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ)
    (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) (τ : Ω → WithTop ℕ) :
    stoppedValue (postdocReward n fun j ↦ countAbove X (Finset.range j) j) τ =ᵐ[μ]
      stoppedValue (fun i ω ↦ if i < n ∧ countAbove X (Finset.range n) i ω = 1 then (1 : ℝ) else 0)
        τ := by
  have hrank : ∀ᵐ ω ∂μ, ∀ i, i < n →
      rankAfter (fun j ↦ countAbove X (Finset.range j) j) i (n - 1 - i) ω =
        countAbove X (Finset.range n) i ω :=
    ae_all_iff.2 fun i ↦ Filter.eventually_imp_distrib_left.2 fun hi ↦ by
      have h := ae_rankAfter_countAbove_eq (i := i) (l := n - 1 - i) hind hid hcont (by omega)
      rwa [show i + (n - 1 - i) + 1 = n by omega] at h
  filter_upwards [hrank] with ω hω
  simp only [stoppedValue, postdocReward_def, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  exact if_congr (and_congr_right fun hi ↦ by rw [hω _ hi]) rfl rfl

/-- **The value of the postdoc problem.** Let `X 0, …, X (n - 1)`, with `n ≥ 2`, be measurable,
independent, identically distributed qualities whose law has no atoms, observed through their
relative ranks. The greatest probability of selecting the second best candidate, over stopping times
of the filtration of the relative ranks that stop at one of the candidates, is
`⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`.

See Vanderbei, *The postdoc variant of the secretary problem*, Theorems 1 and 2, and Bayón et al.,
*The best-or-worst and the postdoc problems*, Theorem 7. -/
theorem isGreatest_integral_stoppedValue_postdocReward_countAbove (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i : Fin n ↦ X i) μ) (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ)
    (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) (hn : 2 ≤ n) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ,
      IsStoppingTime (rankFiltration (fun i ↦ countAbove X (Finset.range i) i)
        fun i ↦ measurable_countAbove hX _ _) τ ∧ (∀ ω, τ ω < n) ∧
      ∫ ω, stoppedValue (fun i ω ↦
        if i < n ∧ countAbove X (Finset.range n) i ω = 1 then (1 : ℝ) else 0) τ ω ∂μ = x}
      (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1))) := by
  simpa only [integral_congr_ae (stoppedValue_postdocReward_countAbove_ae_eq hind hid hcont _)]
    using isGreatest_integral_stoppedValue_postdocReward (fun i ↦ measurable_countAbove hX _ _)
      (isRelativeRanks_countAbove hX hind hid hcont) hn

/-- **The optimal rule of the postdoc problem.** Under the hypotheses of
`TauCeti.isGreatest_integral_stoppedValue_postdocReward_countAbove`, the greatest probability is
attained by passing over the first `⌊n/2⌋` candidates and then taking the first one who is second
best so far. -/
theorem integral_stoppedValue_postdocRule_countAbove (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i : Fin n ↦ X i) μ) (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ)
    (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) (hn : 2 ≤ n) :
    ∫ ω, stoppedValue (fun i ω ↦
        if i < n ∧ countAbove X (Finset.range n) i ω = 1 then (1 : ℝ) else 0)
      (postdocRule n fun i ↦ countAbove X (Finset.range i) i) ω ∂μ =
      ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n * (n - 1)) := by
  rw [← integral_congr_ae (stoppedValue_postdocReward_countAbove_ae_eq hind hid hcont _)]
  exact integral_stoppedValue_postdocRule (fun i ↦ measurable_countAbove hX _ _)
    (isRelativeRanks_countAbove hX hind hid hcont) hn

end CountAbove

end TauCeti
