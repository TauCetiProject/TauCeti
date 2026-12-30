/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Secretary.CountAbove
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# The final rank of a candidate given the relative ranks

In the secretary problem `n` candidates arrive in uniformly random order and only their relative
ranks `R 0, R 1, …` are observed (`TauCeti.IsRelativeRanks`). Stopping at candidate `i` with a goal
other than the best candidate, such as the second best, needs the conditional law of the rank of
candidate `i` among all `n` candidates given the relative ranks up to time `i`.

The rank of candidate `i` can be followed through the relative ranks. A later candidate `j` is
better than candidate `i` exactly when `R j` is at most the rank of `i` among the candidates before
`j`, and then the rank of `i` goes up by one. This recursion defines `TauCeti.rankAfter R i l`, the
rank of candidate `i` after `l` more candidates have arrived.

The main result is the conditional law: given the relative ranks up to time `i + l`, if candidate
`i` then has rank `r`, its final rank is `m` with probability
$$\frac{\binom{m}{r}\binom{n - 1 - m}{i + l - r}}{\binom{n}{i + l + 1}}.$$
This is the proportion of the sets of `i + l + 1` positions in the final ranking that contain
position `m` and exactly `r` better positions.

In the variants of the secretary problem, stopping at candidate `i` wins if its final rank lies in a
given set `S`: `{1}` for the second best candidate, `{0, n - 1}` for the best or the worst one. The
corresponding reward is `TauCeti.finalRankReward n S R`.

## Main definitions

* `TauCeti.rankAfter R i l`: the number of candidates among `0, …, i + l` better than candidate `i`,
  computed from the relative ranks.
* `TauCeti.finalRankReward n S R`: the indicator that candidate `i < n` has its final rank among `n`
  candidates in `S`.
* `TauCeti.finalRankReward_apply_eq_one_iff`, `TauCeti.finalRankReward_apply_eq_zero_iff`: stopping
  at `i` wins exactly when `i < n` and the final rank of candidate `i` is in `S`, and loses
  otherwise.

## Main results

* `TauCeti.rankAfter_countAbove`: for relative ranks of qualities `X`, if no later quality ties with
  `X i`, then `rankAfter` counts the candidates among `0, …, i + l` better than `i`.
* `TauCeti.ae_rankAfter_countAbove_eq`: for i.i.d. qualities without atoms, this holds almost
  surely; `TauCeti.ae_forall_rankAfter_countAbove_eq` is the statement for the final ranks of all
  `n` candidates at once, and `TauCeti.stoppedValue_finalRankReward_countAbove_ae_eq` the resulting
  form of the reward at a stopping time.
* `TauCeti.condExp_indicator_rankAfter_eq`: the conditional law of the final rank.

## References

* R. J. Vanderbei, *The postdoc variant of the secretary problem*, preprint (2011): the case
  `m = 1` with `r = 0` and `r = 1`.
* L. Bayón, P. Fortuny Ayuso, J. M. Grau, A. M. Oller-Marcén, M. M. Ruiz, *The best-or-worst and the
  postdoc problems*, arXiv:1706.07185v1 (2017), §5.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

variable {Ω α : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {R : ℕ → Ω → ℕ} {n i l m : ℕ}
  {ω : Ω}

/-! ### The rank of a candidate after later arrivals -/

/-- The rank of candidate `i` after `l` more candidates have arrived, that is the number of
candidates among `0, …, i + l` better than `i`, computed from the relative ranks `R`: it starts at
`R i`, and the arrival of candidate `j` raises it by one exactly when `R j` is at most its current
value. -/
def rankAfter (R : ℕ → Ω → ℕ) (i : ℕ) : ℕ → Ω → ℕ
  | 0, ω => R i ω
  | l + 1, ω => rankAfter R i l ω + if R (i + l + 1) ω ≤ rankAfter R i l ω then 1 else 0

/-- On arrival, the rank of candidate `i` is its relative rank. -/
@[simp]
theorem rankAfter_zero (R : ℕ → Ω → ℕ) (i : ℕ) : rankAfter R i 0 = R i := (rfl)

/-- The arrival of candidate `i + l + 1` raises the rank of candidate `i` by one exactly when its
relative rank is at most the current rank of `i`. -/
theorem rankAfter_add_one (R : ℕ → Ω → ℕ) (i l : ℕ) (ω : Ω) :
    rankAfter R i (l + 1) ω =
      rankAfter R i l ω + if R (i + l + 1) ω ≤ rankAfter R i l ω then 1 else 0 := (rfl)

/-- For measurable relative ranks, the rank of candidate `i` after `l` more arrivals is measurable
for the rank filtration at time `i + l`: it is determined by the relative ranks up to that time. -/
theorem measurable_rankAfter (hR : ∀ i, Measurable (R i)) (i l : ℕ) :
    Measurable[rankFiltration R hR (i + l)] (rankAfter R i l) := by
  induction l with
  | zero => simpa only [rankAfter_zero] using measurable_rankFiltration hR le_rfl
  | succ l ih =>
    have hl := ih.mono ((rankFiltration R hR).mono (Nat.le_succ (i + l))) le_rfl
    have hr := measurable_rankFiltration hR (le_refl (i + l + 1))
    rw [show rankAfter R i (l + 1) = fun ω ↦
      rankAfter R i l ω + if R (i + l + 1) ω ≤ rankAfter R i l ω then 1 else 0 from
      funext (rankAfter_add_one R i l)]
    exact (measurable_of_countable fun p : ℕ × ℕ ↦ p.1 + if p.2 ≤ p.1 then 1 else 0).comp
      (hl.prodMk hr)

/-- If the relative rank of candidate `i` is at most `i`, then its rank after `l` more arrivals is
at most `i + l`. -/
theorem rankAfter_le (h : R i ω ≤ i) (l : ℕ) : rankAfter R i l ω ≤ i + l := by
  induction l with
  | zero => rw [rankAfter_zero, add_zero]; exact h
  | succ l ih => rw [rankAfter_add_one]; split_ifs <;> omega

/-! ### Rewards depending on the final rank -/

/-- The reward for stopping at a candidate whose final rank lies in `S`: the indicator that `i < n`
and the number of the `n` candidates better than candidate `i` is in `S`. For `S = {0}` the goal is
the best candidate, for `S = {1}` the second best, and for `S = {n - 1}` the worst. -/
noncomputable def finalRankReward (n : ℕ) (S : Set ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) : Ω → ℝ :=
  {ω | i < n ∧ rankAfter R i (n - 1 - i) ω ∈ S}.indicator 1

variable {S : Set ℕ}

/-- The reward for a final rank in `S` as an indicator. -/
theorem finalRankReward_def (n : ℕ) (S : Set ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) :
    finalRankReward n S R i = {ω | i < n ∧ rankAfter R i (n - 1 - i) ω ∈ S}.indicator 1 :=
  (rfl)

/-- There is no reward for stopping after the last candidate, that is, at a time `i ≥ n`. -/
@[simp]
theorem finalRankReward_of_le (h : n ≤ i) : finalRankReward n S R i = 0 := by
  ext ω
  simp [finalRankReward_def, h.not_gt]

/-- For a candidate `i < n`, the last one included, the reward is the indicator that the final rank
of candidate `i` is in `S`. -/
theorem finalRankReward_of_lt (h : i < n) :
    finalRankReward n S R i = {ω | rankAfter R i (n - 1 - i) ω ∈ S}.indicator 1 := by
  simp [finalRankReward_def, h]

/-- Stopping at `i` wins exactly when `i < n` and the final rank of candidate `i` is in `S`. -/
@[simp]
theorem finalRankReward_apply_eq_one_iff :
    finalRankReward n S R i ω = 1 ↔ i < n ∧ rankAfter R i (n - 1 - i) ω ∈ S := by
  classical simp [finalRankReward_def, Set.indicator_apply]

/-- Stopping at `i` loses exactly when `i ≥ n` or the final rank of candidate `i` is not in `S`. -/
@[simp]
theorem finalRankReward_apply_eq_zero_iff :
    finalRankReward n S R i ω = 0 ↔ (i < n → rankAfter R i (n - 1 - i) ω ∉ S) := by
  simp [finalRankReward_def]

/-- The reward takes only the values `0` and `1`. -/
theorem finalRankReward_apply_eq_zero_or_eq_one (ω : Ω) :
    finalRankReward n S R i ω = 0 ∨ finalRankReward n S R i ω = 1 := by
  rw [finalRankReward_def]
  exact Set.indicator_eq_zero_or_self _ _ ω

/-- For measurable relative ranks, the reward for a final rank in `S` is measurable. -/
theorem measurable_finalRankReward (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    Measurable (finalRankReward n S R i) := by
  rw [finalRankReward_def, Set.ofPred_and]
  exact measurable_one.indicator ((MeasurableSet.const _).inter
    ((rankFiltration R hR).le _ _ (measurable_rankAfter hR i _ (.of_discrete (s := S)))))

/-- For measurable relative ranks, the reward for a final rank in `S` is integrable for a finite
measure. -/
theorem integrable_finalRankReward [IsFiniteMeasure μ] (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    Integrable (finalRankReward n S R i) μ := by
  refine .of_bound (measurable_finalRankReward hR i).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rcases finalRankReward_apply_eq_zero_or_eq_one (n := n) (S := S) (R := R) (i := i) ω
    with h | h <;> simp [h]

section LinearOrder

variable [LinearOrder α]

/-- If no later candidate among `0, …, i + l` ties with candidate `i`, the rank computed from the
relative ranks of the qualities `X` is the number of candidates among `0, …, i + l` better than
`i`. -/
theorem rankAfter_countAbove {X : ℕ → Ω → α}
    (hne : ∀ j, i < j → j ≤ i + l → X i ω ≠ X j ω) :
    rankAfter (fun j ↦ countAbove X (range j) j) i l ω = countAbove X (range (i + l + 1)) i ω := by
  induction l with
  | zero => simp [range_add_one]
  | succ l ih =>
    -- The new candidate is better than `i` exactly when its relative rank is at most that of `i`.
    have hlt : X i ω < X (i + l + 1) ω ↔ countAbove X (range (i + l + 1)) (i + l + 1) ω ≤
        countAbove X (range (i + l + 1)) i ω := by
      rw [countAbove_le_countAbove_iff (mem_range.2 (by omega)),
        (hne (i + l + 1) (by omega) le_rfl).le_iff_lt]
    rw [rankAfter_add_one, ih fun j hj hjl ↦ hne j hj (by omega), ← add_assoc,
      range_add_one (n := i + l + 1), countAbove_insert X notMem_range_self]
    simp only [hlt]

/-- For independent, identically distributed qualities whose law has no atoms, the rank of candidate
`i` after `l` more arrivals computed from the relative ranks is almost surely the number of
candidates among `0, …, i + l` better than `i`. For `l = n - 1 - i` this is the final rank. -/
theorem ae_rankAfter_countAbove_eq [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {X : ℕ → Ω → α} (hind : iIndepFun (fun i : Fin n ↦ X i) μ)
    (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ) (hcont : ∀ x, μ {ω | X 0 ω = x} = 0)
    (hl : i + l < n) :
    ∀ᵐ ω ∂μ, rankAfter (fun j ↦ countAbove X (range j) j) i l ω =
      countAbove X (range (i + l + 1)) i ω := by
  have := hind.isProbabilityMeasure
  filter_upwards [ae_injective_of_pairwise_indepFun_of_identDistrib
    (fun _ _ hij ↦ hind.indepFun hij) (fun i ↦ hid i i.isLt) hcont] with ω hω
  exact rankAfter_countAbove fun j hj hjl h ↦
    hj.ne (congrArg Fin.val (@hω ⟨i, by omega⟩ ⟨j, by omega⟩ h))

/-- For independent, identically distributed qualities whose law has no atoms, almost surely the
final rank of every candidate `i < n` computed from the relative ranks is the number of the `n`
candidates better than `i`. -/
theorem ae_forall_rankAfter_countAbove_eq [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {X : ℕ → Ω → α} (hind : iIndepFun (fun i : Fin n ↦ X i) μ)
    (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ) (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) :
    ∀ᵐ ω ∂μ, ∀ i < n, rankAfter (fun j ↦ countAbove X (range j) j) i (n - 1 - i) ω =
      countAbove X (range n) i ω :=
  ae_all_iff.2 fun i ↦ Filter.eventually_imp_distrib_left.2 fun hi ↦ by
    have h := ae_rankAfter_countAbove_eq (i := i) (l := n - 1 - i) hind hid hcont (by omega)
    rwa [show i + (n - 1 - i) + 1 = n by omega] at h

/-- For independent, identically distributed qualities whose law has no atoms, the reward for a
final rank in `S` at a stopping time is almost surely the indicator that the number of the `n`
candidates better than the selected one is in `S`. -/
theorem stoppedValue_finalRankReward_countAbove_ae_eq [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {X : ℕ → Ω → α} (hind : iIndepFun (fun i : Fin n ↦ X i) μ)
    (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ) (hcont : ∀ x, μ {ω | X 0 ω = x} = 0)
    (S : Set ℕ) (τ : Ω → WithTop ℕ) :
    stoppedValue (finalRankReward n S fun j ↦ countAbove X (range j) j) τ =ᵐ[μ]
      stoppedValue (fun i ↦ {ω | i < n ∧ countAbove X (range n) i ω ∈ S}.indicator 1) τ := by
  classical
  filter_upwards [ae_forall_rankAfter_countAbove_eq hind hid hcont] with ω hω
  simp only [stoppedValue, finalRankReward_def, Set.indicator_apply, Set.mem_ofPred_eq]
  exact if_congr (and_congr_right fun hi ↦ by rw [hω _ hi]) rfl rfl

end LinearOrder

/-! ### The conditional law of the final rank -/

/-- The conditional probability that the final rank among `n` candidates is `m`, for a candidate of
rank `r` among the first `i + 1`. -/
private noncomputable def finalRankProb (n m i r : ℕ) : ℝ :=
  m.choose r * (n - 1 - m).choose (i - r) / n.choose (i + 1)

/-- The probabilities `finalRankProb` average over the next relative rank: of its `i + 2` values,
`r + 1` raise the rank `r` by one. -/
private theorem finalRankProb_succ {r : ℕ} (hr : r ≤ i) (hi : i + 1 < n) (hm : m < n) :
    ((i : ℝ) + 2)⁻¹ * ((r + 1) * finalRankProb n m (i + 1) (r + 1) +
      (i + 1 - r) * finalRankProb n m (i + 1) r) = finalRankProb n m i r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hm
  have hA := Nat.cast_choose_mul_sub (R := ℝ) m r
  have hB := Nat.cast_choose_mul_sub (R := ℝ) t s
  have hC := Nat.cast_choose_mul_sub (R := ℝ) n (r + s + 1)
  have h1 : (n.choose (r + s + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hi.le).ne'
  have h2 : (n.choose (r + s + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne'
  have hnt : (n : ℝ) = m + t + 1 := by exact_mod_cast ht
  have h3 : (r : ℝ) + s + 2 ≠ 0 := by positivity
  rw [hnt, show r + s + 1 + 1 = r + s + 2 from rfl] at hC
  simp only [finalRankProb, show n - 1 - m = t by omega, show r + s + 1 - (r + 1) = s by omega,
    show r + s + 1 - r = s + 1 by omega, show r + s - r = s by omega,
    show r + s + 1 + 1 = r + s + 2 from rfl]
  push_cast at hC ⊢
  field_simp
  linear_combination -(n.choose (r + s + 1) * t.choose s : ℝ) * hA -
    (n.choose (r + s + 1) * m.choose r : ℝ) * hB + (m.choose r * t.choose s : ℝ) * hC

/-- Once all candidates have arrived, the final rank is the current rank. -/
private theorem finalRankProb_self {r : ℕ} (hm : m < i + 1) (hr : r ≤ i) :
    finalRankProb (i + 1) m i r = if r = m then 1 else 0 := by
  rcases lt_trichotomy r m with h | rfl | h
  · simp [finalRankProb, h.ne, Nat.choose_eq_zero_of_lt (show i - m < i - r by omega)]
  · simp [finalRankProb]
  · simp [finalRankProb, h.ne', Nat.choose_eq_zero_of_lt h]

/-- Summing `f` over the ranks of candidate `i` after the next arrival: `c + 1` of the `k + 2`
values of the next relative rank raise the rank `c` by one. -/
private theorem sum_range_add_ite {c k : ℕ} (hc : c ≤ k) (f : ℕ → ℝ) :
    ∑ r ∈ range (k + 2), f (c + if r ≤ c then 1 else 0) =
      (c + 1) * f (c + 1) + (k + 1 - c) * f c := by
  have h1 : ∀ r ∈ range (c + 1), f (c + if r ≤ c then 1 else 0) = f (c + 1) := fun r hr ↦ by
    rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hr))]
  have h2 : ∀ r ∈ Ico (c + 1) (k + 2), f (c + if r ≤ c then 1 else 0) = f c := fun r hr ↦ by
    rw [ite_eq_right (Nat.not_le.2 (mem_Ico.1 hr).1), add_zero]
  rw [← sum_range_add_sum_Ico _ (show c + 1 ≤ k + 2 by omega), sum_congr rfl h1, sum_congr rfl h2,
    sum_const, sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The conditional law of the final rank, by backward induction on the number `l` of arrivals after
candidate `i`. -/
private theorem condExp_indicator_rankAfter_eq_finalRankProb (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hm : m < n) (hl : i + l < n) :
    μ[{ω | rankAfter R i (n - 1 - i) ω = m}.indicator (1 : Ω → ℝ) | rankFiltration R hR (i + l)]
      =ᵐ[μ] fun ω ↦ finalRankProb n m (i + l) (rankAfter R i l ω) := by
  have := h.isProbabilityMeasure
  obtain ⟨L, rfl⟩ : ∃ L, n = i + L + 1 := ⟨n - 1 - i, by omega⟩
  rw [show i + L + 1 - 1 - i = L by omega]
  have hrank : ∀ᵐ ω ∂μ, R i ω ≤ i := h.ae_rank_le (hR _).aemeasurable (by omega)
  refine Nat.decreasingInduction (n := L) (motive := fun l _ ↦
    μ[{ω | rankAfter R i L ω = m}.indicator (1 : Ω → ℝ) | rankFiltration R hR (i + l)]
      =ᵐ[μ] fun ω ↦ finalRankProb (i + L + 1) m (i + l) (rankAfter R i l ω))
    (fun l hl ih ↦ ?_) ?_ (by omega : l ≤ L)
  · have hf : Integrable (fun ω ↦ finalRankProb (i + L + 1) m (i + (l + 1))
        (rankAfter R i (l + 1) ω)) μ := integrable_condExp.congr ih
    simp only [rankAfter_add_one] at hf ⊢
    refine (condExp_condExp_of_le ((rankFiltration R hR).mono (by omega))
      ((rankFiltration R hR).le (i + (l + 1)))).symm.trans ((condExp_congr_ae ih).trans ?_)
    refine (Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      ((rankFiltration R hR).le (i + l)) (measurable_rankAfter hR i l) (hR (i + l + 1))
      (h.indep_comap_rankFiltration hR (by omega) (by omega))
      (f := fun p : ℕ × ℕ ↦ finalRankProb (i + L + 1) m (i + l + 1)
        (p.1 + if p.2 ≤ p.1 then 1 else 0))
      (measurable_of_countable _).aestronglyMeasurable hf).trans ?_
    filter_upwards [hrank] with ω hω
    rw [integral_map (hR _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      h.integral_comp_rank (hR _).aemeasurable (by omega)
        (fun r ↦ finalRankProb (i + L + 1) m (i + l + 1)
          (rankAfter R i l ω + if r ≤ rankAfter R i l ω then 1 else 0))]
    have hc := rankAfter_le hω l
    generalize rankAfter R i l ω = c at hc ⊢
    rw [← finalRankProb_succ hc (by omega) hm,
      show i + l + 1 + 1 = i + l + 2 from rfl,
      sum_range_add_ite hc (finalRankProb (i + L + 1) m (i + l + 1)), smul_eq_mul]
    push_cast
    ring
  · have hset : MeasurableSet[rankFiltration R hR (i + L)] {ω | rankAfter R i L ω = m} :=
      measurable_rankAfter hR i L (measurableSet_singleton m)
    rw [condExp_of_stronglyMeasurable ((rankFiltration R hR).le _)
      (stronglyMeasurable_one.indicator hset)
      ((integrable_const (1 : ℝ)).indicator ((rankFiltration R hR).le _ _ hset))]
    filter_upwards [hrank] with ω hω
    have hc := rankAfter_le hω L
    simp [Set.indicator_apply, finalRankProb_self hm hc]

/-- **The conditional law of the final rank.** For relative ranks of `n` candidates in uniformly
random order, given the relative ranks up to time `i + l`, the conditional probability that the
final rank of candidate `i` is `m` is `C(m, r) C(n - 1 - m, i + l - r) / C(n, i + l + 1)`, where
`r` is the rank of candidate `i` at that time. For `l = 0` this is the conditional law on the
arrival of candidate `i`, when `r = R i`. -/
theorem condExp_indicator_rankAfter_eq (hR : ∀ j, Measurable (R j)) (h : IsRelativeRanks μ n R)
    (hm : m < n) (hl : i + l < n) :
    μ[{ω | rankAfter R i (n - 1 - i) ω = m}.indicator (1 : Ω → ℝ) | rankFiltration R hR (i + l)]
      =ᵐ[μ] fun ω ↦ (m.choose (rankAfter R i l ω) *
        (n - 1 - m).choose (i + l - rankAfter R i l ω) / n.choose (i + l + 1) : ℝ) := by
  simpa only [finalRankProb] using condExp_indicator_rankAfter_eq_finalRankProb hR h hm hl

end TauCeti
