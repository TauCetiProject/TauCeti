/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LawOfTheIteratedLogarithm.Kolmogorov
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted random signs in the law of the iterated logarithm

For independent signs with deterministic real weights, the variance clock is the sum of
the squared weights. The size of the last weight relative to this clock matters.

* `weighted_khinchin_lil` applies `ProbabilityTheory.iIndepFun.kolmogorov_lil` to signed weights.
* `khinchin_lil_rpow` verifies the growth condition for every power `(k + 1) ^ α` with `α ≥ 0`.
* `doubling_weights_lil_counterexample` shows what goes wrong for doubling
  weights. The growth ratio tends to infinity and the normalised sums converge to zero
  even without independence.

## Reference

A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101
(1929), 126–135, conditions I and II and display (2) on p. 126.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {B : ℕ → ℝ}

/-- Kolmogorov's law for weighted independent random signs. The weights may change sign,
and the variance clock `B` is the sum of their squares. -/
theorem weighted_khinchin_lil (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P)
    (hindep : iIndepFun X P) {w : ℕ → ℝ} (hB : ∀ n, B n = ∑ i ∈ range n, w i ^ 2)
    (htop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ w k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ range n, w i * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n ↦ (((∑ i ∈ range n, w i * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = -1 := by
  have hi : iIndepFun (fun k ω ↦ w k * X k ω) P :=
    hindep.comp (fun k x ↦ w k * x) (by intro k; fun_prop)
  refine hi.kolmogorov_lil (m := fun k ↦ |w k|)
    (fun k ↦ (hlaw k).aemeasurable.const_mul _) ?_ ?_ ?_ htop ?_
  · intro k
    rw [integral_const_mul, (hlaw k).integral_rademacherMeasure, mul_zero]
  · intro k
    filter_upwards [(hlaw k).ae_norm_eq_one_of_rademacherMeasure] with ω hω
    simp [abs_mul, ← Real.norm_eq_abs, hω]
  · intro n
    rw [hB]
    exact sum_congr rfl fun i _ ↦ by
      simp [mul_pow, integral_const_mul, (hlaw i).integral_pow_rademacherMeasure]
  · simpa only [abs_zero, abs_div, abs_of_nonneg (sqrt_nonneg _)] using hm.abs

/-- For power weights, the variance clock diverges and the last weight is negligible
on Kolmogorov's scale. -/
theorem tendsto_rpow_weight_variance_and_growth_ratio {α : ℝ} (hα : 0 ≤ α)
    (hB : ∀ n, B n = ∑ i ∈ range n, ((i : ℝ) + 1) ^ (α * 2)) :
    Tendsto B atTop atTop ∧
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ α /
      √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0) := by
  have htop : Tendsto B atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [hB]
    simpa using sum_le_sum (s := range n) fun i _ ↦
      one_le_rpow (by simp : 1 ≤ (i : ℝ) + 1) (by positivity : 0 ≤ α * 2)
  refine ⟨htop, ?_⟩
  let c := α * 2 + 1
  have hc : 0 < c := by unfold c; positivity
  have hlim : Tendsto (fun x : ℝ ↦ √(c ^ 2 * (log x / x))) atTop (𝓝 0) := by
    simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (c ^ 2)).sqrt
  have hn : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim.comp hn)
    (.of_forall fun k ↦ by positivity) ?_
  filter_upwards [((tendsto_log_atTop.comp htop).comp
    (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 1)] with k hk
  let n := k + 1
  have hn0 : 0 < (n : ℝ) := by unfold n; positivity
  have hl : 1 < log (B n) := hk
  have hb : 0 < B n := by
    rw [hB]
    exact sum_pos (fun i _ ↦ by positivity) (nonempty_range_iff.mpr k.succ_ne_zero)
  have hll := log_pos hl
  have hpow : (n : ℝ) ^ c = ((n : ℝ) ^ α) ^ 2 * n := by
    rw [rpow_add_one hn0.ne', rpow_mul hn0.le, rpow_two]
  -- Compare the sum with the integral below and the last rectangle above.
  have hlo : (n : ℝ) ^ c ≤ c * B n := by
    have hmono : MonotoneOn (fun x : ℝ ↦ x ^ (α * 2)) (Set.Icc 0 (0 + n : ℝ)) :=
      fun x hx _ _ hxy ↦ rpow_le_rpow hx.1 hxy (by positivity)
    have h := hmono.integral_le_sum
    rw [integral_rpow (Or.inl (by linarith : -1 < α * 2))] at h
    rw [mul_comm, ← div_le_iff₀ hc, hB]
    simpa [c, Real.zero_rpow hc.ne'] using h
  have hhi : B n ≤ (n : ℝ) ^ c := by
    rw [hB, rpow_add_one hn0.ne', mul_comm _ (n : ℝ)]
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range n)
      (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (α * 2)) ((n : ℝ) ^ (α * 2))
      (fun i hi ↦ rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)) (by positivity))
  have hlog := (log_le_self (zero_le_one.trans hl.le)).trans (log_le_log hb hhi)
  rw [log_rpow hn0] at hlog
  simp only [Function.comp_apply, ← Nat.cast_add_one]
  rw [← sqrt_sq (rpow_nonneg hn0.le α), ← sqrt_div (sq_nonneg _)]
  apply sqrt_le_sqrt
  rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ hb hn0]
  rw [hpow] at hlo
  nlinarith only [mul_le_mul_of_nonneg_right hlo hll.le,
    mul_le_mul_of_nonneg_left hlog (mul_pos hc hb).le]

/-- Independent signs weighted by `(k + 1) ^ α` obey the law of the iterated logarithm
for every nonnegative real exponent, including constant weights at `α = 0`. -/
theorem khinchin_lil_rpow (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P)
    (hindep : iIndepFun X P) {α : ℝ} (hα : 0 ≤ α)
    (hB : ∀ n, B n = ∑ i ∈ range n, ((i : ℝ) + 1) ^ (α * 2)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ range n, ((i : ℝ) + 1) ^ α * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n ↦ (((∑ i ∈ range n, ((i : ℝ) + 1) ^ α * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = -1 := by
  obtain ⟨htop, hm⟩ := tendsto_rpow_weight_variance_and_growth_ratio hα hB
  refine weighted_khinchin_lil hlaw hindep ?_ htop hm
  intro n
  rw [hB]
  exact sum_congr rfl fun i _ ↦ by rw [rpow_mul (by positivity), rpow_two]

/-- Doubling weights violate Kolmogorov's growth condition. Although the sum of squares
`B n = (4 ^ n - 1) / 3` tends to infinity, the ratio in the growth condition also tends
to infinity. Every sequence bounded in absolute value by one, in particular every path of
signs, has normalised weighted sums tending to zero. -/
theorem doubling_weights_lil_counterexample
    (hB : ∀ n, B n = ∑ i ∈ range n, ((2 : ℝ) ^ i) ^ 2) :
    Tendsto B atTop atTop ∧
    Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k / √(B (k + 1) / log (log (B (k + 1)))))
      atTop atTop ∧
    ∀ x : ℕ → ℝ, (∀ i, |x i| ≤ 1) →
      Tendsto (fun n ↦ (∑ i ∈ range n, 2 ^ i * x i) /
        √(2 * B n * log (log (B n)))) atTop (𝓝 0) := by
  have heq (n : ℕ) : B n = ((4 : ℝ) ^ n - 1) / 3 := by
    rw [hB]
    simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
    norm_num [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
  have ht : Tendsto B atTop atTop := by
    rw [funext heq]
    have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
    simpa only [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1) hp).atTop_div_const
      (by norm_num : (0 : ℝ) < 3)
  have hl := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht))
  have hb (n : ℕ) : 0 ≤ B n := by rw [hB]; positivity
  have hs (n : ℕ) : ((2 : ℝ) ^ n) ^ 2 = 3 * B n + 1 := by
    rw [heq, ← pow_mul, mul_comm n, pow_mul]
    ring
  refine ⟨ht, ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_
      ((hl.comp (tendsto_add_atTop_nat 1)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [(ht.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_gt_atTop 0)] with k hk
    have hupper : √(B (k + 1)) ≤ 2 ^ k * 2 := by
      rw [← pow_succ, sqrt_le_iff]
      exact ⟨by positivity, by rw [hs]; linarith [hb (k + 1)]⟩
    have hpos : 0 < B (k + 1) := hk
    simp only [Function.comp_apply]
    rw [sqrt_div (hb _), div_div_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hupper (sqrt_nonneg _)).trans_eq (by ring)
  · intro x hx
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hl.const_div_atTop 2) (.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    have hsum : |∑ i ∈ range n, 2 ^ i * x i| ≤ 2 ^ n := by
      refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum (g := fun i ↦ (2 : ℝ) ^ i) fun i _ ↦ ?_).trans ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ i)]
        exact mul_le_of_le_one_right (by positivity) (hx i)
      · norm_num [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    have hlow : (2 : ℝ) ^ n ≤ 2 * √(2 * B n) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity), hs]
      linarith
    simp only [Function.comp_apply, abs_div, abs_of_nonneg (sqrt_nonneg _)]
    rw [sqrt_mul (by positivity), ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2
      (hsum.trans hlow)) (sqrt_nonneg _)

end TauCeti.Probability
