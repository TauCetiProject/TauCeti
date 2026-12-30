/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Hörmander's condition for Calderón–Zygmund kernels on doubling spaces

On a space of homogeneous type the size of a Calderón–Zygmund kernel `K` at `(x, y)` is measured
against `V(x, y) = μ(B(x, d(x, y)))` rather than a power of `d(x, y)`. Its smoothness estimate in
the second variable reads

`‖K x y - K x y'‖ μ(B(x, d(x, y))) ≤ C (d(y, y') / d(x, y)) ^ ε` whenever `2 d(y, y') ≤ d(x, y)`,

for an exponent `ε`. This estimate implies **Hörmander's condition**

`∫_{d(x, y') > 2 d(y, y')} ‖K x y - K x y'‖ dμ(x) ≤ D² C / (1 - 2 ^ (-ε))`
(`TauCeti.IsDoubling.setLIntegral_enorm_sub_le`), where `D` is the doubling constant of `μ`; the
bound is finite when `ε > 0`. This is the kernel input of the weak type `(1, 1)` bound for
Calderón–Zygmund operators on doubling spaces.

The proof sums over the annuli `2ⁿ d(y, y') ≤ d(x, y') < 2ⁿ⁺¹ d(y, y')`. On the `n`-th annulus the
integrand is at most `C 2^(-n ε) / μ(B(x, 2ⁿ d(y, y')))`, and doubling compares the ball
`B(x, 2ⁿ d(y, y'))` with the ball `B(y', 2ⁿ⁺¹ d(y, y'))` containing the annulus. The summation is
stated for any function with such a majorant
(`TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le`).

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
* E. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Chapter I.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.IsDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {D : ℝ≥0}

/-- A point at distance `d ≥ 2ⁿ s` from `y₀` has `(s / d) ^ ε ≤ (2 ^ (-ε)) ^ n`. -/
private theorem div_rpow_le_rpow_neg_pow {s d ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (n : ℕ)
    (hd : 2 ^ n * s ≤ d) : (s / d) ^ ε ≤ ((2 : ℝ) ^ (-ε)) ^ n := by
  have hd0 : 0 < d := (by positivity : 0 < (2 : ℝ) ^ n * s).trans_le hd
  have h : s / d ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [div_le_iff₀ hd0, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hd
  calc (s / d) ^ ε ≤ (((2 : ℝ) ^ n)⁻¹) ^ ε := Real.rpow_le_rpow (by positivity) h hε.le
    _ = ((2 : ℝ) ^ (-ε)) ^ n := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
        ring_nf

/-- On the annulus `2ⁿ s ≤ d(x, y₀) < 2ⁿ⁺¹ s` within `d(x, y₀) > 2 s`, a function with the
majorant of `TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le` has integral at most
`D² C (2 ^ (-ε)) ^ n`. -/
private theorem setLIntegral_annulus_le [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {g : X → ℝ≥0∞} {y₀ : X} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {C : ℝ≥0∞}
    (hg : ∀ x, 2 * s < dist x y₀ →
      g x * μ (ball x (dist x y₀)) ≤ C * ENNReal.ofReal ((s / dist x y₀) ^ ε)) (n : ℕ) :
    ∫⁻ x in {x | 2 * s < dist x y₀} ∩
        ({x | 2 ^ n * s ≤ dist x y₀} ∩ {x | dist x y₀ < 2 ^ (n + 1) * s}), g x ∂μ ≤
      D ^ 2 * C * ENNReal.ofReal ((2 : ℝ) ^ (-ε)) ^ n := by
  set q := ENNReal.ofReal ((2 : ℝ) ^ (-ε))
  set A := {x | 2 * s < dist x y₀} ∩
    ({x | 2 ^ n * s ≤ dist x y₀} ∩ {x | dist x y₀ < 2 ^ (n + 1) * s})
  have hm : Measurable fun x ↦ dist x y₀ := (continuous_id.dist continuous_const).measurable
  set V := μ (ball y₀ (2 ^ (n + 1) * s))
  have hV0 : V ≠ 0 := (measure_ball_pos μ y₀ (by positivity)).ne'
  have hVt : V ≠ ∞ := hD.measure_ball_ne_top y₀ _
  have hpt : ∀ x ∈ A, g x ≤ D ^ 2 * C * q ^ n / V := by
    rintro x ⟨hx, hxn, hxn'⟩
    simp only [mem_ofPred_eq] at hx hxn hxn'
    rw [ENNReal.le_div_iff_mul_le (.inl hV0) (.inl hVt)]
    -- `B(y₀, 2ⁿ⁺¹ s) ⊆ B(x, 2² 2ⁿ s)`, whose measure is at most `D² μ(B(x, d(x, y₀)))`.
    have hball : V ≤ D ^ 2 * μ (ball x (dist x y₀)) :=
      calc V ≤ μ (ball x (2 ^ 2 * (2 ^ n * s))) := by
            refine measure_mono (ball_subset_ball' ?_)
            rw [dist_comm]
            have h2 : (2 : ℝ) ^ (n + 1) * s = 2 * (2 ^ n * s) := by ring
            rw [h2] at hxn' ⊢
            linarith
        _ ≤ D ^ 2 * μ (ball x (2 ^ n * s)) := hD.measure_ball_two_pow_mul_le x _ 2
        _ ≤ D ^ 2 * μ (ball x (dist x y₀)) := by gcongr
    have hq : ENNReal.ofReal ((s / dist x y₀) ^ ε) ≤ q ^ n := by
      rw [← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (div_rpow_le_rpow_neg_pow hs hε n hxn)
    calc g x * V ≤ g x * (D ^ 2 * μ (ball x (dist x y₀))) := by gcongr
      _ = D ^ 2 * (g x * μ (ball x (dist x y₀))) := mul_left_comm _ _ _
      _ ≤ D ^ 2 * (C * q ^ n) := mul_le_mul_right ((hg x hx).trans (mul_le_mul_right hq C)) _
      _ = D ^ 2 * C * q ^ n := (mul_assoc _ _ _).symm
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hm).inter
    ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const))
  calc ∫⁻ x in A, g x ∂μ ≤ ∫⁻ _ in A, D ^ 2 * C * q ^ n / V ∂μ := setLIntegral_mono' hAm hpt
    _ = D ^ 2 * C * q ^ n / V * μ A := setLIntegral_const _ _
    _ ≤ D ^ 2 * C * q ^ n / V * V :=
        mul_le_mul_right (measure_mono fun x (hx : x ∈ A) ↦ mem_ball.2 hx.2.2) _
    _ = D ^ 2 * C * q ^ n := ENNReal.div_mul_cancel hV0 hVt

/-- The summation over annuli of `TauCeti.IsDoubling.setLIntegral_le_of_mul_measure_ball_le`,
for `s > 0` and `ε > 0`. -/
private theorem setLIntegral_le_of_mul_measure_ball_le_of_pos [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {g : X → ℝ≥0∞} {y₀ : X} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    {C : ℝ≥0∞} (hg : ∀ x, 2 * s < dist x y₀ →
      g x * μ (ball x (dist x y₀)) ≤ C * ENNReal.ofReal ((s / dist x y₀) ^ ε)) :
    ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤
      D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ := by
  set q := ENNReal.ofReal ((2 : ℝ) ^ (-ε))
  -- The annuli `2ⁿ s ≤ d(x, y₀) < 2ⁿ⁺¹ s`, restricted to `d(x, y₀) > 2 s`.
  set A : ℕ → Set X := fun n ↦
    {x | 2 * s < dist x y₀} ∩ ({x | 2 ^ n * s ≤ dist x y₀} ∩ {x | dist x y₀ < 2 ^ (n + 1) * s})
  have hcover : {x | 2 * s < dist x y₀} ⊆ ⋃ n, A n := by
    intro x hx
    have h1 : 1 ≤ dist x y₀ / s := by
      rw [le_div_iff₀ hs]
      linarith [mem_ofPred_eq ▸ hx]
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near h1 one_lt_two
    exact mem_iUnion.2 ⟨n, hx, (le_div_iff₀ hs).1 hn, (div_lt_iff₀ hs).1 hn'⟩
  have hA (n : ℕ) : ∫⁻ x in A n, g x ∂μ ≤ D ^ 2 * C * q ^ n :=
    setLIntegral_annulus_le hD hs hε hg n
  calc ∫⁻ x in {x | 2 * s < dist x y₀}, g x ∂μ ≤ ∫⁻ x in ⋃ n, A n, g x ∂μ :=
        lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ x in A n, g x ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n, D ^ 2 * C * q ^ n := tsum_le_tsum hA
    _ = D ^ 2 * C * (1 - q)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **Summation over annuli on a doubling space.** Let `μ` be a locally finite doubling measure
with constant `D`, `s ≥ 0`, and `g` a function bounded off `closedBall y₀ (2 s)` by
`C (s / d(x, y₀)) ^ ε / μ(B(x, d(x, y₀)))`. Then the integral of `g` over `d(x, y₀) > 2 s` is at
most `D² C / (1 - 2 ^ (-ε))`, independently of `s` and `y₀`. The bound is finite for `ε > 0`. -/
theorem setLIntegral_le_of_mul_measure_ball_le (hD : IsDoubling μ D) {g : X → ℝ≥0∞} {y₀ : X}
    {s ε : ℝ} (hs : 0 ≤ s) {C : ℝ≥0∞}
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

/-- **The Calderón–Zygmund smoothness estimate implies Hörmander's condition** on a doubling
space. Let `μ` be a locally finite doubling measure with constant `D`, and let `K` satisfy

`‖K x y - K x y'‖ μ(B(x, d(x, y))) ≤ C (d(y, y') / d(x, y)) ^ ε` whenever `2 d(y, y') ≤ d(x, y)`.

Then `∫_{d(x, y') > 2 d(y, y')} ‖K x y - K x y'‖ dμ(x) ≤ D² C / (1 - 2 ^ (-ε))` for all `y`,
`y'`. The bound is finite for `ε > 0`. -/
theorem setLIntegral_enorm_sub_le (hD : IsDoubling μ D) {E : Type*} [SeminormedAddCommGroup E]
    {K : X → X → E} {C : ℝ≥0∞} {ε : ℝ}
    (hK : ∀ x y y', 2 * dist y y' ≤ dist x y →
      ‖K x y - K x y'‖ₑ * μ (ball x (dist x y)) ≤ C * ENNReal.ofReal ((dist y y' / dist x y) ^ ε))
    (y y' : X) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹ :=
  hD.setLIntegral_le_of_mul_measure_ball_le dist_nonneg fun x hx ↦ by
    have h := hK x y' y (by rw [dist_comm]; exact hx.le)
    rwa [eNorm_sub_rev, dist_comm y' y] at h

end TauCeti.IsDoubling
