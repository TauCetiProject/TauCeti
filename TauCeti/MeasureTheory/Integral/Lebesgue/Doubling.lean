/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.ShellSum

/-!
# Summation over annuli on a doubling space

Let `μ` be a locally finite doubling measure with constant `D` on a pseudometric space, and `g` a
function on `X` with

`g x μ(B(x, d(x, y₀))) ≤ C (s / d(x, y₀)) ^ ε` whenever `d(x, y₀) > 2 s`.

Then the integral of `g` over `d(x, y₀) > 2 s` is at most `D² C / (1 - 2 ^ (-ε))`, independently
of `s ≥ 0` and `y₀` (`TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le`); for `C < ∞`
and `ε > 0` this bound is finite.

The proof sums over the annuli `2ⁿ s ≤ d(x, y₀) < 2ⁿ⁺¹ s`. On the `n`-th annulus `g` is at most
`C 2^(-n ε) / μ(B(x, 2ⁿ s))`, and doubling compares the ball `B(x, 2ⁿ s)` with the ball
`B(y₀, 2ⁿ⁺¹ s)` containing the annulus. This is the estimate behind Hörmander's condition for
Calderón–Zygmund kernels on spaces of homogeneous type.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.IsDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

omit [OpensMeasurableSpace X] in
/-- On the annulus `2ⁿ s ≤ d(x, y₀) < 2ⁿ⁺¹ s` within `d(x, y₀) > 2 s`, a function with the
majorant of `TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le` has integral at most
`D² C (2 ^ (-ε)) ^ n`. -/
private theorem setLIntegral_annulus_le (hD : IsDoubling μ D)
    {g : X → ℝ≥0∞} {y₀ : X} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {C : ℝ≥0∞}
    (hg : ∀ x, 2 * s < dist x y₀ →
      g x * μ (ball x (dist x y₀)) ≤ C * ENNReal.ofReal ((s / dist x y₀) ^ ε)) (n : ℕ) :
    ∫⁻ x in {x | 2 * s < dist x y₀} ∩
        ({x | 2 ^ n * s ≤ dist x y₀} ∩ {x | dist x y₀ < 2 ^ (n + 1) * s}), g x ∂μ ≤
      D ^ 2 * C * ENNReal.ofReal ((2 : ℝ) ^ (-ε)) ^ n := by
  set q := ENNReal.ofReal ((2 : ℝ) ^ (-ε))
  -- The annulus lies in `B(y₀, 2ⁿ⁺¹ s)`.
  refine setLIntegral_le_of_measure_le_of_forall_mul_le (m := μ (ball y₀ (2 ^ (n + 1) * s)))
    (measure_mono fun x hx ↦ mem_ball.2 hx.2.2) ?_
  rintro x ⟨hx, hxn, hxn'⟩
  simp only [mem_ofPred_eq] at hx hxn hxn'
  -- `B(y₀, 2ⁿ⁺¹ s) ⊆ B(x, 2² 2ⁿ s)`, whose measure is at most `D² μ(B(x, d(x, y₀)))`.
  have hball : μ (ball y₀ (2 ^ (n + 1) * s)) ≤ D ^ 2 * μ (ball x (dist x y₀)) :=
    calc μ (ball y₀ (2 ^ (n + 1) * s)) ≤ μ (ball x (2 ^ 2 * (2 ^ n * s))) := by
          refine measure_mono (ball_subset_ball' ?_)
          rw [dist_comm]
          have h2 : (2 : ℝ) ^ (n + 1) * s = 2 * (2 ^ n * s) := by ring
          rw [h2] at hxn' ⊢
          linarith
      _ ≤ D ^ 2 * μ (ball x (2 ^ n * s)) := hD.measure_ball_two_pow_mul_le x _ 2
      _ ≤ D ^ 2 * μ (ball x (dist x y₀)) := by gcongr
  have hq : ENNReal.ofReal ((s / dist x y₀) ^ ε) ≤ q ^ n := by
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.inv_pow_rpow zero_le_two]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hε.le)
    rw [div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hxn
  calc g x * μ (ball y₀ (2 ^ (n + 1) * s)) ≤ g x * (D ^ 2 * μ (ball x (dist x y₀))) := by gcongr
    _ = D ^ 2 * (g x * μ (ball x (dist x y₀))) := mul_left_comm _ _ _
    _ ≤ D ^ 2 * (C * q ^ n) := mul_le_mul_right ((hg x hx).trans (mul_le_mul_right hq C)) _
    _ = D ^ 2 * C * q ^ n := (mul_assoc _ _ _).symm

/-- The summation over annuli of `TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le`,
for `s > 0` and `ε > 0`. -/
private theorem setLIntegral_le_of_mul_measure_ball_le_of_pos (hD : IsDoubling μ D)
    {g : X → ℝ≥0∞} {y₀ : X} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {C : ℝ≥0∞}
    (hg : ∀ x, 2 * s < dist x y₀ →
      g x * μ (ball x (dist x y₀)) ≤ C * ENNReal.ofReal ((s / dist x y₀) ^ ε)) :
    ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤
      D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ := by
  set U := {x | 2 * s < dist x y₀}
  have hU : MeasurableSet U :=
    measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
  -- The annuli `2ⁿ s ≤ d(x, y₀) < 2ⁿ⁺¹ s` cover `U`.
  have hcover : U ⊆ ⋃ n : ℕ, {x | 2 ^ n * s ≤ dist x y₀} ∩ {x | dist x y₀ < 2 ^ (n + 1) * s} := by
    intro x hx
    have h1 : 1 ≤ dist x y₀ / s := by
      rw [le_div_iff₀ hs]
      linarith [mem_ofPred_eq ▸ hx]
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near h1 one_lt_two
    exact mem_iUnion.2 ⟨n, (le_div_iff₀ hs).1 hn, (div_lt_iff₀ hs).1 hn'⟩
  rw [← lintegral_indicator hU, mul_comm]
  refine lintegral_le_of_shells (support_indicator_subset.trans hcover) fun n ↦ ?_
  rw [setLIntegral_indicator hU]
  exact (setLIntegral_annulus_le hD hs hε hg n).trans_eq (mul_comm _ _)

/-- **Summation over annuli on a doubling space.** Let `μ` be a locally finite doubling measure
with constant `D`, `s ≥ 0`, and `g` a function bounded off `closedBall y₀ (2 s)` by
`C (s / d(x, y₀)) ^ ε / μ(B(x, d(x, y₀)))`. Then the integral of `g` over `d(x, y₀) > 2 s` is at
most `D² C / (1 - 2 ^ (-ε))`, independently of `s` and `y₀`. The bound is finite when `C < ∞`
and `ε > 0`. -/
theorem setLIntegral_le_of_mul_measure_ball_le [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {g : X → ℝ≥0∞} {y₀ : X} {s ε : ℝ} (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hg : ∀ x, 2 * s < dist x y₀ →
      g x * μ (ball x (dist x y₀)) ≤ C * ENNReal.ofReal ((s / dist x y₀) ^ ε)) :
    ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤
      D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := hD.isOpenPosMeasure hμ
  -- Where the majorant vanishes, so does `g`, since balls of positive radius have positive
  -- measure.
  have hzero (h0 : ∀ x, 2 * s < dist x y₀ → C * ENNReal.ofReal ((s / dist x y₀) ^ ε) = 0) :
      ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤
        D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ := by
    have hz : ∀ x ∈ {x | 2 * s < dist x y₀}, g x ≤ 0 := fun x hx ↦ by
      have hpos := measure_ball_pos μ x ((mul_nonneg zero_le_two hs).trans_lt hx)
      have h := (hg x hx).trans_eq (h0 x hx)
      exact ((mul_eq_zero.1 (nonpos_iff_eq_zero.1 h)).resolve_right hpos.ne').le
    calc ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤ ∫⁻ _ in {x | 2 * s < dist x y₀}, 0 ∂μ :=
          setLIntegral_mono'
            (measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable) hz
      _ ≤ _ := by rw [lintegral_zero]; exact zero_le
  rcases eq_or_ne C 0 with rfl | hC
  · exact hzero fun _ _ ↦ zero_mul _
  rcases le_or_gt ε 0 with hε | hε
  · -- For `ε ≤ 0` the bound is infinite.
    have h1 : 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (-ε)) :=
      ENNReal.one_le_ofReal.2 (Real.one_le_rpow one_le_two (by linarith))
    have hD0 : (D : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (one_pos.trans_le (hD.one_le hμ)).ne'
    rw [tsub_eq_zero_of_le h1, ENNReal.inv_zero,
      ENNReal.mul_top (mul_ne_zero (pow_ne_zero _ hD0) hC)]
    exact le_top
  rcases hs.eq_or_lt with rfl | hs
  · exact hzero fun x _ ↦ by rw [zero_div, Real.zero_rpow hε.ne', ENNReal.ofReal_zero, mul_zero]
  exact setLIntegral_le_of_mul_measure_ball_le_of_pos hD hs hε hg

end TauCeti.IsDoubling
