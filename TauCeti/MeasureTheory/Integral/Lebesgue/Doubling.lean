/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summation over annuli on a doubling space

Let `μ` be a doubling measure with constant `D` on a pseudometric space, and `g` a
function on `X` with

`g x μ(B(x, d(x, y₀))) ≤ C (s / d(x, y₀)) ^ ε` whenever `d(x, y₀) > 2 s`.

Then the integral of `g` over `d(x, y₀) > 2 s` is at most `D² C / (1 - 2 ^ (-ε))`, independently
of `s ≥ 0` and `y₀` (`TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le`); for `C < ∞`
and `ε > 0` this bound is finite.

For positive `s` and `ε`, the estimate on the complement of the open ball includes the
boundary sphere and gives the sharper constant `D² C / (2 ^ ε - 1)`. On each dyadic annulus
`2ⁿ s ≤ d(x, y₀) < 2ⁿ⁺¹ s` with `n ≥ 1`, two doublings bound the measure of the enclosing
ball by `D² μ(B(x, d(x, y₀)))`. As in `TauCeti.setLIntegral_ofReal_dist_rpow_neg_mul_le`,
the resulting geometric sum controls the tail. Restricting the integrand by an indicator
gives the strict-range estimate.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.IsDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- If `f(x) μ(B(x, dist x y)) ≤ C (r / dist x y)^δ` outside the open ball of radius `2r`
about `y`, then the integral there is at most `D² C / (2^δ - 1)`. This includes the boundary
sphere, which can have positive measure even for a doubling measure. -/
theorem setLIntegral_compl_ball_le_of_mul_measure_ball_le (hD : IsDoubling μ D)
    {y : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {C : ℝ≥0∞} {f : X → ℝ≥0∞}
    (hf : ∀ x, 2 * r ≤ dist x y →
      f x * μ (ball x (dist x y)) ≤ C * ENNReal.ofReal ((r / dist x y) ^ δ)) :
    ∫⁻ x in {x | 2 * r ≤ dist x y}, f x ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  let q : ℝ := 2 ^ (-δ)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hsum : (∑' k : ℕ, ENNReal.ofReal (q ^ (k + 1))) = ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
    have hratio : 1 / (2 ^ δ - 1) = q * (1 - q)⁻¹ := by
      have h₂ : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow one_lt_two hδ
      unfold q
      rw [Real.rpow_neg zero_le_two]
      field_simp
    simp_rw [ENNReal.ofReal_pow hq₀]
    rw [ENNReal.tsum_geometric_add_one, hratio, ENNReal.ofReal_mul hq₀,
      ENNReal.ofReal_inv_of_pos (sub_pos.2 hq), ENNReal.ofReal_sub _ hq₀, ENNReal.ofReal_one]
  rw [← hsum, ← ENNReal.tsum_mul_left]
  refine setLIntegral_le_tsum_of_ae_exists_mul_measure_le
    (S := fun k : ℕ ↦ ball y (2 ^ (k + 1) * (2 * r))) (.of_forall fun x hx ↦ ?_)
  have hr' := mul_pos two_pos hr
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hr').2 hx) one_lt_two
  refine ⟨k, mem_ball.2 ((div_lt_iff₀ hr').1 hk'), ?_⟩
  have hlow : 2 ^ (k + 1) * r ≤ dist x y := by
    rw [pow_succ, mul_assoc]
    exact (le_div_iff₀ hr').1 hk
  have hvol : μ (ball y (2 ^ (k + 1) * (2 * r))) ≤
      (D : ℝ≥0∞) ^ 2 * μ (ball x (dist x y)) := by
    refine (measure_mono (ball_subset_ball' ?_)).trans (hD.measure_ball_two_pow_mul_le x _ 2)
    nlinarith [dist_comm x y, dist_nonneg (x := x) (y := y)]
  have hdecay : (r / dist x y) ^ δ ≤ q ^ (k + 1) := by
    unfold q
    rw [Real.rpow_neg zero_le_two, inv_pow, Real.rpow_pow_comm zero_le_two,
      ← Real.inv_rpow (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (hr'.trans_le hx)).2
      ((le_inv_mul_iff₀ (by positivity)).2 hlow)) hδ.le
  calc
    _ ≤ f x * ((D : ℝ≥0∞) ^ 2 * μ (ball x (dist x y))) := by gcongr
    _ ≤ (D : ℝ≥0∞) ^ 2 * (C * ENNReal.ofReal ((r / dist x y) ^ δ)) := by
      rw [mul_left_comm]
      gcongr _ * ?_
      exact hf x hx
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- **Summation over annuli on a doubling space.** Let `μ` be a doubling measure
with constant `D`, `s ≥ 0`, and `g` a function bounded off `closedBall y₀ (2 s)` by
`C (s / d(x, y₀)) ^ ε / μ(B(x, d(x, y₀)))`. Then the integral of `g` over `d(x, y₀) > 2 s` is at
most `D² C / (1 - 2 ^ (-ε))`, independently of `s` and `y₀`. The bound is finite when `C < ∞`
and `ε > 0`. -/
theorem setLIntegral_le_of_mul_measure_ball_le [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    {g : X → ℝ≥0∞} {y₀ : X} {s ε : ℝ} (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hg : ∀ x, 2 * s < dist x y₀ →
      g x * μ (ball x (dist x y₀)) ≤ C * ENNReal.ofReal ((s / dist x y₀) ^ ε)) :
    ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤
      D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := hD.isOpenPosMeasure hμ
  set U := {x | 2 * s < dist x y₀}
  have hU : MeasurableSet U :=
    measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
  -- Where the majorant vanishes, so does `g` by positivity of ball measures.
  have hzero (h0 : ∀ x, 2 * s < dist x y₀ → C * ENNReal.ofReal ((s / dist x y₀) ^ ε) = 0) :
      ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤
        D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ := by
    rw [setLIntegral_eq_zero hU]
    · exact zero_le
    intro x hx
    have hpos := measure_ball_pos μ x ((mul_nonneg zero_le_two hs).trans_lt hx)
    exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 ((hg x hx).trans_eq (h0 x hx)))).resolve_right
      hpos.ne'
  rcases eq_or_ne C 0 with rfl | hC
  · exact hzero fun _ _ ↦ zero_mul _
  rcases le_or_gt ε 0 with hε | hε
  · -- For `ε ≤ 0` the bound is infinite.
    have h1 : 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (-ε)) :=
      ENNReal.one_le_ofReal.2 (Real.one_le_rpow one_le_two (by linarith))
    have hD0 : (D : ℝ≥0∞) ≠ 0 := fun h ↦
      (measure_ball_pos μ y₀ (mul_pos two_pos one_pos)).not_ge
        ((hD.measure_ball_two_mul_le y₀ 1).trans_eq (by rw [h, zero_mul]))
    rw [tsub_eq_zero_of_le h1, ENNReal.inv_zero,
      ENNReal.mul_top (mul_ne_zero (pow_ne_zero _ hD0) hC)]
    exact le_top
  rcases hs.eq_or_lt with rfl | hs
  · exact hzero fun x _ ↦ by rw [zero_div, Real.zero_rpow hε.ne', ENNReal.ofReal_zero, mul_zero]
  have hsub : U ⊆ {x | 2 * s ≤ dist x y₀} := fun x (hx : 2 * s < dist x y₀) ↦ hx.le
  rw [← inter_eq_self_of_subset_left hsub, ← setLIntegral_indicator hU]
  refine (hD.setLIntegral_compl_ball_le_of_mul_measure_ball_le hs hε (C := C) ?_).trans ?_
  · intro x _
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]; exact hg x hx
    · simp [indicator_of_notMem hx]
  · refine mul_le_mul_right ?_ _
    have h₂ : (1 : ℝ) < 2 ^ ε := Real.one_lt_rpow one_lt_two hε
    rw [one_div, ENNReal.ofReal_inv_of_pos (sub_pos.2 h₂), ENNReal.inv_le_inv,
      Real.rpow_neg zero_le_two, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    nlinarith [sq_nonneg ((2 : ℝ) ^ ε - 1)]

end TauCeti.IsDoubling
