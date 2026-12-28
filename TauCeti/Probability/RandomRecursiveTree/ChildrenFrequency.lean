/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomRecursiveTree.Growth
public import TauCeti.Probability.RandomRecursiveTree.LimitFrequency
import TauCeti.Analysis.SpecificLimits.Averaging
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.RandomRecursiveTree.StrongLaw

/-!
# The empirical out-degree distribution of random recursive trees

At time `n` a random recursive tree has the `n + 1` labels `0, …, n`. The empirical distribution of
their out-degrees gives to `k` the proportion `h.childrenFrequency n k` of labels with exactly `k`
children. Under the growth law with parameters `(α, θ)`, `0 ≤ α ≤ 1`, it converges almost surely in
total variation to the distribution `TauCeti.RandomRecursiveTree.limitFrequency α`. The limit does
not depend on `θ`, which only affects the weight of the root. It is geometric for uniform
attachment and a shifted Yule–Simon law for attachment proportional to the degree. The latter is the
power law that Bollobás, Riordan, Spencer and Tusnády established for a closely related process of
growing graphs.

The proof follows the number `Tₙ` of labels with more than `k` children. It increases by one at
the steps at which the new vertex chooses a parent with `k` children, and the conditional
probability of this is `(1 - α + α k) (T'ₙ - Tₙ) / (n + θ) + O(1 / n)`, where `T'ₙ` is the number
of labels with at least `k` children. So up to an accumulated noise of order `o(n)`
(`TauCeti.RandomRecursiveTree.History.FollowsGrowth.ae_tendsto_sum_sub_sum_chance_mul_div`),
`Tₙ` satisfies a linear recursion whose forcing is known by induction on `k`.

## Main definitions

* `TauCeti.RandomRecursiveTree.History.childrenFrequency`: the proportion of labels with exactly `k`
  children at time `n`.

## Main results

* `TauCeti.RandomRecursiveTree.History.hasSum_childrenFrequency`: these proportions add up to `1`.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.ae_tendsto_childrenFrequency`: almost surely,
  for every `k` the proportion of labels with `k` children converges.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.ae_tendsto_tsum_abs_childrenFrequency_sub`:
  **almost surely, the empirical out-degree distribution converges in total variation**.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), Proposition 10.3 and
  Theorem 13.6, for convergence in probability at each `k` under uniform and degree attachment.
* B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free random
  graph process*, Random Structures Algorithms **18** (2001), 279–290.
-/

public section

open Filter Finset Function MeasureTheory Topology

namespace TauCeti.RandomRecursiveTree

namespace History

variable {α θ : ℝ} {μ : Measure History}

/-! ### The empirical distribution -/

/-- The proportion of the labels `0, …, n` that have exactly `k` children at time `n`. -/
noncomputable def childrenFrequency (h : History) (n k : ℕ) : ℝ :=
  #{i ∈ range (n + 1) | h.children n i = k} / (n + 1)

/-- The defining formula of the empirical out-degree distribution. -/
theorem childrenFrequency_def (h : History) (n k : ℕ) :
    h.childrenFrequency n k = #{i ∈ range (n + 1) | h.children n i = k} / (n + 1) := (rfl)

/-- The empirical out-degree frequencies are nonnegative. -/
theorem childrenFrequency_nonneg (h : History) (n k : ℕ) : 0 ≤ h.childrenFrequency n k := by
  rw [childrenFrequency]
  positivity

/-- At time `n` no label has `k > n` children. -/
theorem childrenFrequency_eq_zero_of_lt (h : History) {n k : ℕ} (hk : n < k) :
    h.childrenFrequency n k = 0 := by
  rw [childrenFrequency, filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_div]
  intro i _ hik
  have := h.children_le n i
  omega

/-- The empirical out-degree distribution at time `n` is a probability distribution on `ℕ`. -/
theorem hasSum_childrenFrequency (h : History) (n : ℕ) : HasSum (h.childrenFrequency n) 1 := by
  have hsum : ∑ k ∈ range (n + 1), h.childrenFrequency n k = 1 := by
    have hmaps : ∀ i ∈ range (n + 1), h.children n i ∈ range (n + 1) := fun i _ ↦
      mem_range.mpr (Nat.lt_succ_of_le (h.children_le n i))
    simp only [childrenFrequency, ← sum_div]
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmaps, card_range]
    push_cast
    exact div_self (by positivity)
  exact hsum ▸ hasSum_sum_of_ne_finset_zero fun k hk ↦
    h.childrenFrequency_eq_zero_of_lt (by simpa using hk)

/-- The empirical out-degree distribution at time `n` depends only on the first `n` entries of the
history. -/
theorem dependsOn_childrenFrequency (n k : ℕ) :
    DependsOn (fun h : History ↦ h.childrenFrequency n k) (Set.Iio n) := by
  intro g h hgh
  have (i : ℕ) : children g n i = children h n i := dependsOn_children n i hgh
  simp only [childrenFrequency, this]

/-- The empirical out-degree frequencies are measurable functions of the history. -/
theorem measurable_childrenFrequency (n k : ℕ) :
    Measurable fun h : History ↦ h.childrenFrequency n k :=
  (dependsOn_childrenFrequency n k).measurable (Set.finite_Iio n)

/-! ### Labels with many children -/

/-- The number of the labels `0, …, n` with at least `k` children at time `n`. -/
private def tailCount (h : History) (n k : ℕ) : ℕ := #{i ∈ range (n + 1) | k ≤ h.children n i}

private theorem tailCount_zero (h : History) (n : ℕ) : h.tailCount n 0 = n + 1 := by
  simp [tailCount]

/-- The labels with at least `k` children have exactly `k` or at least `k + 1` children. -/
private theorem card_add_tailCount (h : History) (n k : ℕ) :
    #{i ∈ range (n + 1) | h.children n i = k} + h.tailCount n (k + 1) = h.tailCount n k := by
  simp only [tailCount, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by split_ifs <;> omega

/-- The indicator that the vertex `n + 1` attaches to a label with `k` children. -/
private def hit (k n : ℕ) (h : History) : ℝ := if h.children n (h n) = k then 1 else 0

/-- The number of labels with more than `k` children increases when the new vertex attaches to a
label with `k` children. -/
private theorem tailCount_succ (h : History) (n k : ℕ) :
    (h.tailCount (n + 1) (k + 1) : ℝ) = h.tailCount n (k + 1) + hit k n h := by
  have hnew : ¬k + 1 ≤ h.children (n + 1) (n + 1) := by simp [h.children_eq_zero_of_le le_rfl]
  have hle : (h n : ℕ) ∈ range (n + 1) := mem_range.mpr (h n).isLt
  have hsplit (i : ℕ) : (if k + 1 ≤ h.children (n + 1) i then 1 else 0 : ℝ) =
      (if k + 1 ≤ h.children n i then 1 else 0) +
        if (h n : ℕ) = i then (if h.children n i = k then 1 else 0) else 0 := by
    rw [children_succ]
    split_ifs <;> first | omega | norm_num
  simp only [tailCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hit]
  rw [sum_range_succ]
  simp only [hnew, hsplit, sum_add_distrib, sum_ite_eq, hle, ↓reduceIte, add_zero]

private theorem dependsOn_hit (k n : ℕ) : DependsOn (hit k n) (Set.Iio (n + 1)) := by
  intro g h hgh
  have h₁ : g n = h n := hgh n (by simp)
  have h₂ : children g n (h n) = children h n (h n) :=
    dependsOn_children n _ fun j hj ↦ hgh j (Set.Iio_subset_Iio n.le_succ hj)
  simp only [hit, h₁, h₂]

/-- The conditional probability that the new vertex attaches to a label with `k` children, up to a
correction for the weight of the root. -/
private theorem sum_chance_mul_hit (h : History) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∑ i : Fin (n + 1), h.chance α θ n i * hit k n (update h n i) =
      ((1 - α + α * k) * (h.tailCount n k - h.tailCount n (k + 1)) +
        if h.children n 0 = k then θ - (1 - α) else 0) / (n + θ) := by
  have hhit (i : Fin (n + 1)) :
      hit k n (update h n i) = if h.children n i = k then 1 else 0 := by
    have : children (update h n i) n i = h.children n i :=
      dependsOn_children n i fun j hj ↦ update_of_ne (Set.mem_Iio.mp hj).ne _ _
    simp only [hit, update_self, this]
  have hterm (i : ℕ) : h.weight α θ n i * (if h.children n i = k then 1 else 0) =
      (1 - α + α * k) * (if h.children n i = k then 1 else 0) +
        if i = 0 then (if h.children n 0 = k then θ - (1 - α) else 0) else 0 := by
    rcases eq_or_ne i 0 with rfl | hi
    · by_cases hk : h.children n 0 = k
      · simp only [weight_zero_right, hk, ↓reduceIte]; ring
      · simp [hk]
    · by_cases hk : h.children n i = k
      · simp [weight_of_ne_zero _ _ _ _ hi, hk, hi]
      · simp [hk, hi]
  have hcard : (h.tailCount n k : ℝ) - h.tailCount n (k + 1) =
      ∑ i ∈ range (n + 1), if h.children n i = k then 1 else 0 := by
    rw [← h.card_add_tailCount n k, card_filter]
    push_cast
    ring
  have hroot : 0 ∈ range (n + 1) := by simp
  simp only [hhit, chance_of_ne_zero _ _ _ hn, div_mul_eq_mul_div, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ h.weight α θ n i * if h.children n i = k then 1 else 0),
    sum_congr rfl fun i _ ↦ hterm i]
  simp only [sum_add_distrib, ← mul_sum, hcard, sum_ite_eq', hroot, ↓reduceIte]

/-! ### Convergence -/

/-- On a history along which the noise in the counts is `o(n)`, the proportion of labels with at
least `k` children converges. -/
private theorem tendsto_tailCount_div (hα : 0 ≤ α) (hα₁ : α ≤ 1) (h : History)
    (hnoise : ∀ k, Tendsto (fun n : ℕ ↦ (∑ m ∈ range n, (hit k m h -
      ∑ i : Fin (m + 1), h.chance α θ m i * hit k m (update h m i))) / n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (h.tailCount n k : ℝ) / n) atTop
      (𝓝 (1 - ∑ j ∈ range k, limitFrequency α j)) := by
  induction k with
  | zero =>
    have : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat
    simp only [range_zero, sum_empty, sub_zero]
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [tailCount_zero]
    push_cast
    field_simp
  | succ k ih =>
    set w : ℝ := 1 - α + α * k with hw
    have hw0 : 0 ≤ w := add_nonneg (by linarith) (by positivity)
    set ρ : ℕ → ℝ := fun n ↦ if h.children n 0 = k then θ - (1 - α) else 0 with hρ
    have hρ0 : Tendsto (fun n : ℕ ↦ ρ n / n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat |θ - (1 - α)|)
      rw [norm_div, Real.norm_natCast, Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
      simp only [hρ]
      split_ifs <;> simp
    -- the forcing of the recursion converges by the induction hypothesis
    have ha : Tendsto (fun n : ℕ ↦ (w * h.tailCount n k + ρ n) / (n + θ)) atTop
        (𝓝 (w * (1 - ∑ j ∈ range k, limitFrequency α j))) := by
      have := ((ih.const_mul w).add hρ0).mul (tendsto_natCast_div_add_atTop θ)
      rw [add_zero, mul_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
    have hlim := tendsto_div_natCast_of_succ_eq_one_sub_div_mul_add (b := w) (θ := θ)
      (u := fun n ↦ (h.tailCount n (k + 1) : ℝ)) (by linarith) ha (hnoise k) (by
        filter_upwards [eventually_ne_atTop 0] with n hn
        rw [tailCount_succ, sum_range_succ, sum_chance_mul_hit h hn, ← hw, ← congrFun hρ n]
        ring)
    -- the limit is identified by the balance equations
    have hbal := one_sub_sum_limitFrequency hα (hα₁.trans_lt one_lt_two).ne k
    rw [← hw] at hbal
    have hk : 1 - ∑ j ∈ range k, limitFrequency α j = (1 + w) * limitFrequency α k := by
      rw [sum_range_succ] at hbal
      linarith
    have hval : w * (1 - ∑ j ∈ range k, limitFrequency α j) / (1 + w) =
        1 - ∑ j ∈ range (k + 1), limitFrequency α j := by
      rw [hk, hbal]
      field_simp
    rwa [hval] at hlim

/-- **Almost sure convergence of the out-degree frequencies.** Under a growth law with parameters
`(α, θ)`, `0 ≤ α ≤ 1`, almost surely for every `k` the proportion of labels with exactly `k`
children converges to `limitFrequency α k`. -/
theorem FollowsGrowth.ae_tendsto_childrenFrequency [IsFiniteMeasure μ] (hμ : FollowsGrowth μ α θ)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∀ᵐ h ∂μ, ∀ k, Tendsto (fun n ↦ h.childrenFrequency n k) atTop (𝓝 (limitFrequency α k)) := by
  have hnoise := ae_all_iff.mpr fun k ↦ hμ.ae_tendsto_sum_sub_sum_chance_mul_div (C := 1)
    (dependsOn_hit k) fun m h ↦ by simp only [hit]; split_ifs <;> simp
  filter_upwards [hnoise] with h hh k
  have hlim := ((tendsto_tailCount_div hα hα₁ h hh k).sub
    (tendsto_tailCount_div hα hα₁ h hh (k + 1))).mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [sum_range_succ, mul_one, sub_sub_sub_cancel_left, add_sub_cancel_left] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [childrenFrequency, ← h.card_add_tailCount n k]
  push_cast
  field_simp
  ring

/-- **The empirical out-degree distribution converges in total variation.** Under a growth law with
parameters `(α, θ)`, `0 ≤ α ≤ 1`, almost surely the sum over `k` of the distances between the
proportion of labels with `k` children and its limit `limitFrequency α k` tends to zero. -/
theorem FollowsGrowth.ae_tendsto_tsum_abs_childrenFrequency_sub [IsFiniteMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∀ᵐ h ∂μ, Tendsto (fun n ↦ ∑' k, |h.childrenFrequency n k - limitFrequency α k|)
      atTop (𝓝 0) := by
  have hp := hasSum_limitFrequency hα hα₁
  filter_upwards [hμ.ae_tendsto_childrenFrequency hα hα₁] with h hh
  refine tendsto_tsum_norm_sub_of_tendsto_tsum (fun n ↦ (h.hasSum_childrenFrequency n).summable)
    hp.summable h.childrenFrequency_nonneg hh ?_
  simp only [(h.hasSum_childrenFrequency _).tsum_eq, hp.tsum_eq, tendsto_const_nhds]

end History

end TauCeti.RandomRecursiveTree
