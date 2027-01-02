/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.MDP.FiniteHorizon
public import TauCeti.Topology.UnitInterval.Half
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Checks for backward induction

The main example is a two-period inventory problem with three stock levels, solved by two steps of
backward induction. In each period the owner may first fill the stock up to `2` units, at the
cost `1` plus `2` per unit ordered. Then `0`, `1` or `2` units are demanded, each with probability
`1/3`, and every unit sold earns `6`. The stock left at the end has no value.

* With one period to go the only greedy rule orders exactly when the stock is `0`, and the values
  of the stocks `0, 1, 2` are `1, 4, 6`.
* With two periods to go and `3/5 < γ` the only greedy rule also orders when the stock is `1`, and
  the values are `1 + 11/3 γ`, `3 + 11/3 γ`, `6 + 11/3 γ`.

The rule depends on the time left, and it has to: a stationary policy, randomized or not, attains
the optimal two-period return from every stock level only if `γ ≤ 3/5`.

A second example shows that backward induction applies the greedy rules in the order of the time
left: on two states where the action is the next state, playing the two rules in the wrong order
returns `1` instead of `3`.

The last example shows why terminal values are bounded. For a transition law of infinite mean the
terminal value `g n = n` is not integrable, and the integral that defines its expected next value
is `0`, although the expected next values of the truncations `min n (2 ^ m)` are unbounded.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Section 3.2 for inventory control and Theorem 4.5.1 for backward induction.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TauCeti.Examples.MDPFiniteHorizon

open TauCeti TauCeti.MDP

/-- For one period the largest return is `T g`, the largest one-step value, and every Markov policy
whose first rule is greedy for `g` attains it. -/
example {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Finite A] [Nonempty A]
    (M : MDP S A) (γ : ℝ≥0) (g : BoundedFn S) (s : S) :
    IsGreatest (Set.range fun π : HistoryPolicy S A ↦ M.finiteReturn γ 1 g π s)
      (⨆ a, M.reward s a + γ * M.expect g s a) ∧
    ∀ d : ℕ → S → A, M.IsGreedy γ g (d 0) →
      M.finiteReturn γ 1 g (HistoryPolicy.ofMarkov fun n ↦ ofDet (d n)) s =
        ⨆ a, M.reward s a + γ * M.expect g s a := by
  simp only [← bellman_apply]
  refine ⟨M.isGreatest_finiteReturn γ 1 g s, fun d hd ↦ ?_⟩
  exact M.finiteReturn_ofMarkov_ofDet_eq_iterate_bellman (N := 1)
    (fun n hn ↦ by obtain rfl := Nat.lt_one_iff.1 hn; exact hd) s

/-! ### A two-period inventory problem -/

/-- The demand of one period: `0`, `1` or `2` units, each with probability `1/3`. -/
private def demand : PMF (Fin 3) := (uniformOn (Set.univ : Set (Fin 3))).toPMF

/-- Each demand has probability `1/3`. -/
private theorem demand_apply (d : Fin 3) : demand d = 3⁻¹ := by
  simp [demand, Measure.toPMF_apply]

/-- The stock available for sale: an order fills the stock `s` up to the capacity `2`. -/
private def available (s : Fin 3) (order : Bool) : Fin 3 := if order then 2 else s

/-- The stock left when `y` units are available and `d` units are demanded. -/
private def unsold (y d : Fin 3) : Fin 3 := ⟨y - d, by omega⟩

/-- The inventory problem. The state is the stock, at most `2` units, and the action says whether
to fill it up to `2` units. Then `0`, `1` or `2` units are demanded, each with probability `1/3`,
and the next state is the stock left. The mean reward is `6` per unit sold, minus the cost
`1 + 2 * (2 - s)` of an order. -/
def inventory : MDP (Fin 3) Bool where
  trans s order := demand.map (unsold (available s order))
  reward s order := ∑ d, (demand d).toReal * (6 * (min (available s order) d : Fin 3)) -
    if order then 1 + 2 * (2 - (s : ℝ)) else 0
  rewardBound := 6
  abs_reward_le s order := by
    fin_cases s <;> cases order <;>
      norm_num [demand_apply, available, Fin.sum_univ_three, abs_le]

/-- The next stock is what the demand, uniform on `0, 1, 2`, leaves of the available stock, which is
`2` after an order and `s` without one. -/
theorem trans_inventory (s : Fin 3) (order : Bool) :
    inventory.trans s order = (uniformOn (Set.univ : Set (Fin 3))).toPMF.map
      fun d ↦ ⟨(if order then 2 else s : Fin 3) - d, by omega⟩ := (rfl)

/-- After an order every stock is the next one with probability `1/3`. -/
@[simp]
theorem trans_inventory_true_apply (s t : Fin 3) : inventory.trans s true t = 3⁻¹ := by
  rw [trans_inventory, PMF.map_apply, tsum_fintype]
  fin_cases t <;> simp [Measure.toPMF_apply, Fin.sum_univ_three]

/-- The transition probabilities without an order: row `s` is the law of the next stock. -/
@[simp]
theorem trans_inventory_false_apply (s t : Fin 3) :
    inventory.trans s false t = !![1, 0, 0; 2 / 3, 1 / 3, 0; 1 / 3, 1 / 3, 1 / 3] s t := by
  rw [trans_inventory, PMF.map_apply, tsum_fintype]
  fin_cases s <;> fin_cases t <;>
    simp [Measure.toPMF_apply, Fin.sum_univ_three, ENNReal.mul_inv_cancel,
      ENNReal.div_eq_inv_mul, mul_two]

/-- The rewards in `inventory` are bounded by `6`. -/
@[simp]
theorem rewardBound_inventory : inventory.rewardBound = 6 := (rfl)

/-- The mean reward of an order is `1 + 2 * s`. -/
@[simp]
theorem reward_inventory_true (s : Fin 3) : inventory.reward s true = 1 + 2 * s := by
  simp [inventory, demand_apply, available, Fin.sum_univ_three]
  ring

/-- The mean rewards without an order are `0, 4, 6`. -/
@[simp]
theorem reward_inventory_false (s : Fin 3) : inventory.reward s false = ![0, 4, 6] s := by
  fin_cases s <;> norm_num [inventory, demand_apply, available, Fin.sum_univ_three]

/-- The expected next value in the inventory problem is the average over the three demands. -/
private theorem expect_inventory (v : Fin 3 → ℝ) (s : Fin 3) (order : Bool) :
    inventory.expect v s order = (∑ d, v (unsold (available s order) d)) / 3 := by
  rw [inventory.expect_eq_integral_of_trans_eq_map (f := unsold (available s order)) rfl
    (measurable_of_countable _) (measurable_of_countable _).aestronglyMeasurable,
    demand, Measure.toPMF_toMeasure, Probability.integral_uniformOn_univ]
  simp [div_eq_inv_mul]

/-- After an order the next stock is `0`, `1` or `2`, each with probability `1/3`. -/
@[simp]
theorem expect_inventory_true (v : Fin 3 → ℝ) (s : Fin 3) :
    inventory.expect v s true = (v 0 + v 1 + v 2) / 3 := by
  rw [expect_inventory]
  simp [available, unsold, Fin.sum_univ_three]
  ring

/-- Without an order an empty stock stays empty, the stock `1` is sold with probability `2/3`, and
the full stock behaves as after an order. -/
@[simp]
theorem expect_inventory_false (v : Fin 3 → ℝ) (s : Fin 3) :
    inventory.expect v s false =
      ![v 0, (2 * v 0 + v 1) / 3, (v 0 + v 1 + v 2) / 3] s := by
  rw [expect_inventory]
  fin_cases s <;> simp [available, unsold, Fin.sum_univ_three] <;> ring

/-- The optimal one-period returns of the stocks `0, 1, 2` are `1, 4, 6`. -/
theorem bellman_inventory_zero (γ : ℝ≥0) : ⇑(inventory.bellman γ 0) = ![1, 4, 6] := by
  funext s
  rw [bellman_apply_bool]
  fin_cases s <;> norm_num

/-- The optimal two-period returns of the stocks `0, 1, 2`, for every discount `γ`. At the stock
`1` the maximum compares ordering with not ordering in the first period. -/
theorem iterate_two_bellman_inventory_zero (γ : ℝ≥0) :
    ⇑((inventory.bellman γ)^[2] 0) = ![1 + 11 / 3 * (γ : ℝ),
      max (3 + 11 / 3 * (γ : ℝ)) (4 + 2 * γ), 6 + 11 / 3 * (γ : ℝ)] := by
  have hγ := γ.coe_nonneg
  funext s
  rw [Function.iterate_succ_apply', Function.iterate_one, bellman_apply_bool]
  simp only [reward_inventory_true, reward_inventory_false, expect_inventory_true,
    expect_inventory_false, bellman_inventory_zero]
  fin_cases s <;> norm_num
  · rw [max_eq_left] <;> linarith
  · ring_nf
  · ring

/-- With one period to go, the only greedy rule orders exactly when the stock is `0`. -/
theorem isGreedy_inventory_zero_iff (γ : ℝ≥0) (π : Fin 3 → Bool) :
    inventory.IsGreedy γ 0 π ↔
      π 0 = true ∧ π 1 = false ∧ π 2 = false := by
  simp only [isGreedy_iff, Bool.forall_bool, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  cases π 0 <;> cases π 1 <;> cases π 2 <;> norm_num

/-- With two periods to go, the greedy rules order when the stock is `0` and do not order when it
is `2`. When it is `1` they may order if `3/5 ≤ γ`, and they may decline to order if `γ ≤ 3/5`. -/
theorem isGreedy_inventory_bellman_zero_iff (γ : ℝ≥0) (π : Fin 3 → Bool) :
    inventory.IsGreedy γ (inventory.bellman γ 0) π ↔
      π 0 = true ∧ (if π 1 then 3 / 5 ≤ (γ : ℝ) else (γ : ℝ) ≤ 3 / 5) ∧ π 2 = false := by
  have hγ := γ.coe_nonneg
  simp only [isGreedy_iff, Bool.forall_bool, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, bellman_inventory_zero]
  cases π 0 <;> cases π 1 <;> cases π 2 <;> norm_num <;> grind

/-- For `3/5 ≤ γ` the optimal two-period returns of the stocks `0, 1, 2` are `1 + 11/3 γ`,
`3 + 11/3 γ` and `6 + 11/3 γ`. -/
theorem iterate_two_bellman_inventory_zero_of_le {γ : ℝ≥0} (hγ : 3 / 5 ≤ (γ : ℝ)) :
    ⇑((inventory.bellman γ)^[2] 0) =
      ![1 + 11 / 3 * (γ : ℝ), 3 + 11 / 3 * (γ : ℝ), 6 + 11 / 3 * (γ : ℝ)] := by
  rw [iterate_two_bellman_inventory_zero, max_eq_left (by linarith)]

/-- The two-period returns, for every discount `γ`, of the policy that orders in the first period
when the stock is at most `1` and in the second period when it is `0`. -/
theorem finiteReturn_two_inventory (γ : ℝ≥0) (s : Fin 3) :
    inventory.finiteReturn γ 2 0 (HistoryPolicy.ofMarkov fun n ↦
      ofDet (if n = 0 then ![true, true, false] else ![true, false, false])) s =
        ![1 + 11 / 3 * (γ : ℝ), 3 + 11 / 3 * (γ : ℝ), 6 + 11 / 3 * (γ : ℝ)] s := by
  have h := finiteReturn_two_ofMarkov inventory γ 0 (fun n ↦
    ofDet (if n = 0 then ![true, true, false] else ![true, false, false])) s
  rw [FunLike.coe_zero] at h
  rw [h]
  fin_cases s <;> norm_num <;> ring

/-- **The two-period inventory problem.** For `3/5 ≤ γ`, the policy that orders in the first period
when the stock is at most `1` and in the second period when it is `0` has the largest two-period
return of all history-dependent randomized policies, from every stock. -/
theorem isGreatest_finiteReturn_two_inventory {γ : ℝ≥0} (hγ : 3 / 5 ≤ (γ : ℝ)) (s : Fin 3) :
    IsGreatest (Set.range fun π : HistoryPolicy (Fin 3) Bool ↦ inventory.finiteReturn γ 2 0 π s)
      (inventory.finiteReturn γ 2 0 (HistoryPolicy.ofMarkov fun n ↦
        ofDet (if n = 0 then ![true, true, false] else ![true, false, false])) s) := by
  simpa only [FunLike.coe_zero, iterate_two_bellman_inventory_zero_of_le hγ,
    finiteReturn_two_inventory] using inventory.isGreatest_finiteReturn γ 2 0 s

/-- For `3/5 < γ`, every stationary policy, randomized or not, stays strictly below the optimal
two-period return from the stock `1`. -/
theorem finiteReturn_ofStationary_inventory_lt {γ : ℝ≥0} (hγ : 3 / 5 < (γ : ℝ))
    (π : Fin 3 → PMF Bool) :
    inventory.finiteReturn γ 2 0 (HistoryPolicy.ofStationary π) 1 < 3 + 11 / 3 * γ := by
  -- With one period to go, the policy earns at most the optimal returns `1` and `6` from the
  -- stocks `0` and `2`, and `4 - q` from the stock `1`, where it orders with probability `q`.
  have h0 := inventory.bellmanEval_le_bellman γ π 0 0
  have h2 := inventory.bellmanEval_le_bellman γ π 0 2
  have hsum : (π 1 true).toReal + (π 1 false).toReal = 1 := by
    simpa using (π 1).sum_toReal_eq_one
  have h1 : inventory.bellmanEval γ π 0 1 = 4 - (π 1 true).toReal := by
    simp
    linarith
  have h := inventory.finiteReturn_ofStationary_eq_iterate_bellmanEval γ 2 0 π 1
  rw [FunLike.coe_zero] at h
  rw [h, Function.iterate_succ_apply', Function.iterate_one, bellmanEval_apply, Fintype.sum_bool,
    expect_inventory_true, expect_inventory_false, h1, eq_sub_of_add_eq' hsum]
  have hq : 0 ≤ (π 1 true).toReal := ENNReal.toReal_nonneg
  have hq' : 0 ≤ (π 1 false).toReal := ENNReal.toReal_nonneg
  simp only [bellman_inventory_zero, Matrix.cons_val] at h0 h2
  simp only [reward_inventory_true, reward_inventory_false, Matrix.cons_val, Fin.val_one,
    Nat.cast_one]
  generalize inventory.bellmanEval γ π 0 0 = w₀ at *
  generalize inventory.bellmanEval γ π 0 2 = w₂ at *
  generalize (π 1 true).toReal = q at *
  replace hq' : 0 ≤ 1 - q := by linarith
  calc q * (1 + 2 * 1 + γ * ((w₀ + (4 - q) + w₂) / 3)) +
        (1 - q) * (4 + γ * ((2 * w₀ + (4 - q)) / 3))
      ≤ q * (1 + 2 * 1 + γ * ((1 + (4 - q) + 6) / 3)) +
        (1 - q) * (4 + γ * ((2 * 1 + (4 - q)) / 3)) := by gcongr
    _ < 3 + 11 / 3 * γ := by
      nlinarith [mul_nonneg γ.coe_nonneg (sq_nonneg q), mul_nonneg hq' (sub_pos.2 hγ).le,
        mul_nonneg (mul_nonneg γ.coe_nonneg hq) hq']

/-- A stationary policy attains the optimal two-period return from every stock exactly when
`γ ≤ 3/5`. -/
theorem exists_finiteReturn_ofStationary_inventory_eq_iff (γ : ℝ≥0) :
    (∃ π : Fin 3 → PMF Bool, ∀ s, inventory.finiteReturn γ 2 0 (HistoryPolicy.ofStationary π) s =
      (inventory.bellman γ)^[2] 0 s) ↔ (γ : ℝ) ≤ 3 / 5 := by
  refine ⟨fun ⟨π, hπ⟩ ↦ not_lt.1 fun hγ ↦ ?_, fun hγ ↦ ⟨ofDet ![true, false, false], fun s ↦ ?_⟩⟩
  · refine (finiteReturn_ofStationary_inventory_lt hγ π).ne ((hπ 1).trans ?_)
    rw [iterate_two_bellman_inventory_zero_of_le hγ.le]
    simp
  · rw [HistoryPolicy.ofStationary_eq_ofMarkov]
    simpa using inventory.finiteReturn_ofMarkov_ofDet_eq_iterate_bellman (γ := γ) (N := 2) (g := 0)
      (d := fun _ ↦ ![true, false, false]) (fun n hn ↦ by
        interval_cases n
        · simpa [isGreedy_inventory_bellman_zero_iff] using hγ
        · simpa using (isGreedy_inventory_zero_iff γ ![true, false, false]).2 (by simp)) s

/-! ### The order of the greedy rules -/

/-- Two states where the action is the next state and the action `true` has reward `1`, with
discount `1` and terminal value `2` at `false` and `0` at `true`. Then `T g = 2`, and the optimal
two-period return is `3`, from both states. It is attained by playing `true` first, which is greedy
for `T g`, and `false` second, which is greedy for `g`. In the opposite order the return is `1`. -/
example (M : MDP Bool Bool) (htrans : ∀ s a, M.trans s a = PMF.pure a)
    (hr : ∀ s a, M.reward s a = if a then 1 else 0) (g : BoundedFn Bool) (hg : g false = 2)
    (hg' : g true = 0) (s : Bool) :
    M.bellman 1 g s = 2 ∧ (M.bellman 1)^[2] g s = 3 ∧
      M.IsGreedy 1 (M.bellman 1 g) (fun _ ↦ true) ∧ M.IsGreedy 1 g (fun _ ↦ false) ∧
      M.finiteReturn 1 2 g (HistoryPolicy.ofMarkov fun n ↦ ofDet fun _ ↦ decide (n = 0)) s = 3 ∧
      M.finiteReturn 1 2 g (HistoryPolicy.ofMarkov fun n ↦ ofDet fun _ ↦ decide (n = 1)) s = 1 := by
  have he (v : Bool → ℝ) (s a : Bool) : M.expect v s a = v a :=
    M.expect_eq_of_trans_eq_pure (htrans s a)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [bellman_apply_bool, he, hr, hg, hg']
  · norm_num [bellman_apply_bool, he, hr, hg, hg']
  · norm_num [isGreedy_iff, bellman_apply_bool, he, hr, hg, hg']
  · norm_num [isGreedy_iff, he, hr, hg, hg']
  · rw [finiteReturn_two_ofMarkov]
    norm_num [he, hr, hg, hg']
  · rw [finiteReturn_two_ofMarkov]
    norm_num [he, hr, hg, hg']

/-! ### Terminal values have to be bounded -/

/-- A process on `ℕ` with reward `0` and one action, whose next state is `2 ^ k` with probability
`(1/2) ^ (k + 1)` from every state. This law, the prize of the St. Petersburg game, has infinite
mean. -/
def stPetersburg : MDP ℕ Unit where
  trans _ _ := (geometricMeasure unitInterval.half).toPMF.map (2 ^ ·)
  reward _ _ := 0
  rewardBound := 0
  abs_reward_le _ _ := by simp

/-- The next state in `stPetersburg` is `2 ^ k` for a geometric `k` of success probability `1/2`. -/
theorem trans_stPetersburg (s : ℕ) (a : Unit) :
    stPetersburg.trans s a = (geometricMeasure unitInterval.half).toPMF.map (2 ^ ·) := (rfl)

/-- The rewards in `stPetersburg` are bounded by `0`. -/
@[simp]
theorem rewardBound_stPetersburg : stPetersburg.rewardBound = 0 := (rfl)

/-- The reward in `stPetersburg` is `0`. -/
@[simp]
theorem reward_stPetersburg (s : ℕ) (a : Unit) : stPetersburg.reward s a = 0 := (rfl)

/-- The expected next value in `stPetersburg` as a series, for every `v`. If the series diverges,
both sides are `0`. -/
theorem expect_stPetersburg (v : ℕ → ℝ) (s : ℕ) (a : Unit) :
    stPetersburg.expect v s a = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * v (2 ^ k) := by
  rw [stPetersburg.expect_eq_integral_of_trans_eq_map (f := (2 ^ ·)) rfl
    (measurable_of_countable _) (measurable_of_countable _).aestronglyMeasurable,
    Measure.toPMF_toMeasure, integral_geometricMeasure unitInterval.half_ne_zero]
  refine tsum_congr fun k ↦ ?_
  rw [unitInterval.coe_half, smul_eq_mul, pow_succ]
  norm_num

/-- The transition laws of `stPetersburg` have infinite mean: `g n = n` is not integrable. -/
theorem not_integrable_natCast_stPetersburg (s : ℕ) (a : Unit) :
    ¬Integrable (fun n : ℕ ↦ (n : ℝ)) (stPetersburg.trans s a).toMeasure := fun h ↦ by
  rw [trans_stPetersburg, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.toPMF_toMeasure] at h
  -- Along the geometric law, `g` is `2 ^ k`, at the boundary of the integrable powers.
  have h2 : Integrable (fun k : ℕ ↦ (2 : ℝ) ^ k) (geometricMeasure unitInterval.half) := by
    simpa [Function.comp_def] using h.comp_measurable (measurable_of_countable _)
  have := (Probability.integrable_pow_geometricMeasure_iff unitInterval.half_ne_zero 2).1 h2
  norm_num [unitInterval.coe_half] at this

/-- For the unbounded terminal value `g n = n`, the integral that defines the expected next value in
`stPetersburg` is `0`. -/
theorem expect_natCast_stPetersburg (s : ℕ) (a : Unit) :
    stPetersburg.expect (fun n ↦ (n : ℝ)) s a = 0 := by
  rw [expect_eq_integral, integral_undef (not_integrable_natCast_stPetersburg s a)]

/-- The expected next value in `stPetersburg` of the truncation `min n (2 ^ m)` is at least
`(m + 1) / 2`, so these values are unbounded in `m`, while the integral for `g n = n` itself is
`0`. -/
theorem le_expect_min_stPetersburg (m s : ℕ) (a : Unit) :
    (m + 1) / 2 ≤ stPetersburg.expect (fun n ↦ min (n : ℝ) (2 ^ m)) s a := by
  have h (k : ℕ) (hk : k ∈ range (m + 1)) :
      (1 / 2 : ℝ) ^ (k + 1) * min ((2 ^ k : ℕ) : ℝ) (2 ^ m) = 1 / 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, min_eq_left (pow_le_pow_right₀ one_le_two
      (Nat.lt_succ_iff.1 (mem_range.1 hk))), pow_succ, mul_right_comm, ← mul_pow]
    norm_num
  have hs : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * min ((2 ^ k : ℕ) : ℝ) (2 ^ m) := by
    refine .of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).2 summable_geometric_two).mul_right (2 ^ m : ℝ))
    gcongr
    exact min_le_right _ _
  rw [expect_stPetersburg]
  refine le_trans (le_of_eq ?_) (hs.sum_le_tsum (range (m + 1)) fun k _ ↦ by positivity)
  rw [sum_congr rfl h]
  simp [div_eq_mul_inv]

end TauCeti.Examples.MDPFiniteHorizon
