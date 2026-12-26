/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The tail in the pairing of a Calderón–Zygmund operator with `1`

The pairing of `T1` with a function `g` that is supported in `ball x₀ r` contains the integral of
`(K x y - K x₀ y) * w y * g x`, where `K` is the kernel of `T` and `w` vanishes on
`ball x₀ (2 * r)`. This file proves, for a standard kernel `K` and a measure with
`μ (closedBall x₀ ρ) ≤ A ρⁿ`:

* `TauCeti.IsStandardKernel.integrable_prod_sub_left_mul_mul`: for bounded `w` the integrand is
  integrable on the product;
* `TauCeti.IsStandardKernel.norm_integral_integral_sub_left_mul_mul_le`: for `w` of growth
  `dist y x₀ ^ α`, with `α` less than the smoothness exponent of `K`, the integral is at most a
  constant times `r ^ α * ∫ ‖g‖`.

Both follow from the weighted Hörmander condition
`TauCeti.IsStandardKernel.setLIntegral_enorm_sub_left_mul_dist_rpow_le`.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace IsStandardKernel

/-- The bound for one `x ∈ ball x₀ r` behind the two theorems on the tail below: if, almost
everywhere, `‖w y‖ ≤ H * dist y x₀ ^ α` with `0 ≤ α < δ` and `w = 0` on `ball x₀ (2 * r)`, then
`∫⁻ y, ‖(K x y - K x₀ y) * w y * a‖ₑ` is at most `C A 2ⁿ / (2^(δ - α) - 1) * r ^ α * H * ‖a‖`. -/
private theorem lintegral_enorm_sub_left_mul_mul_le {X 𝕜 : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NonUnitalSeminormedRing 𝕜]
    {K : X → X → 𝕜} {n δ α r : ℝ} {C A H : ℝ≥0} {μ : Measure X} {x₀ x : X} {w : X → 𝕜}
    (h : IsStandardKernel K n C δ) (hα₀ : 0 ≤ α) (hα : α < δ)
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hw : ∀ᵐ y ∂μ, ‖w y‖ ≤ H * dist y x₀ ^ α)
    (hw0 : ∀ᵐ y ∂μ, y ∈ ball x₀ (2 * r) → w y = 0) (hxr : x ∈ ball x₀ r) (a : 𝕜) :
    ∫⁻ y, ‖(K x y - K x₀ y) * w y * a‖ₑ ∂μ ≤
      C * A * ENNReal.ofReal (2 ^ n / (2 ^ (δ - α) - 1) * r ^ α) * (H * ‖a‖ₑ) := by
  set c : ℝ := 2 ^ n / (2 ^ (δ - α) - 1)
  have hc : 0 ≤ c := div_nonneg (by positivity)
    (sub_nonneg.2 (Real.one_le_rpow one_le_two (sub_nonneg.2 hα.le)))
  -- On the support of `w` the weighted Hörmander condition in the first variable applies.
  set T : Set X := {y | 2 * dist x x₀ < dist y x₀}
  have hT : MeasurableSet T := measurableSet_lt (by fun_prop) (by fun_prop)
  have hpt : ∀ᵐ y ∂μ, ‖(K x y - K x₀ y) * w y * a‖ₑ ≤
      T.indicator (fun y ↦ ‖K x y - K x₀ y‖ₑ * ENNReal.ofReal (dist y x₀ ^ α)) y *
        (H * ‖a‖ₑ) := by
    filter_upwards [hw, hw0] with y hyw hy0
    by_cases hy : y ∈ ball x₀ (2 * r)
    · simp [hy0 hy]
    have hyT : y ∈ T := (mul_lt_mul_of_pos_left (mem_ball.1 hxr) two_pos).trans_le (not_lt.1 hy)
    have hyw' : ‖w y‖ₑ ≤ H * ENNReal.ofReal (dist y x₀ ^ α) := by
      simpa only [ofReal_norm, ENNReal.ofReal_mul H.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal hyw
    rw [indicator_of_mem hyT]
    calc _ ≤ ‖K x y - K x₀ y‖ₑ * ‖w y‖ₑ * ‖a‖ₑ :=
          (eNorm_mul_le _ _).trans (by gcongr; exact eNorm_mul_le _ _)
      _ ≤ ‖K x y - K x₀ y‖ₑ * (H * ENNReal.ofReal (dist y x₀ ^ α)) * ‖a‖ₑ := by gcongr
      _ = ‖K x y - K x₀ y‖ₑ * ENNReal.ofReal (dist y x₀ ^ α) * (H * ‖a‖ₑ) := by ring
  calc ∫⁻ y, ‖(K x y - K x₀ y) * w y * a‖ₑ ∂μ ≤ _ := lintegral_mono_ae hpt
    _ = (∫⁻ y in T, ‖K x y - K x₀ y‖ₑ * ENNReal.ofReal (dist y x₀ ^ α) ∂μ) * (H * ‖a‖ₑ) := by
        rw [lintegral_mul_const' _ _ (by finiteness), lintegral_indicator hT]
    _ ≤ C * A * ENNReal.ofReal (c * r ^ α) * (H * ‖a‖ₑ) := by
        gcongr
        refine (h.setLIntegral_enorm_sub_left_mul_dist_rpow_le hα hμ).trans ?_
        gcongr
        exact (mem_ball.1 hxr).le

/-- **The tail in the pairing with `T1` converges.** Let `K` be a standard kernel with values in a
seminormed ring, not necessarily unital, on a second countable metric space with measurable open
sets, and let `μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`. If `w` is almost everywhere strongly
measurable and, almost everywhere, `‖w‖ ≤ M` and `w = 0` on `ball x₀ (2 * r)`, and if `g`
is integrable and vanishes almost everywhere outside `ball x₀ r`, then
`(x, y) ↦ (K x y - K x₀ y) * w y * g x` is integrable for the product measure. -/
theorem integrable_prod_sub_left_mul_mul {X 𝕜 : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NonUnitalSeminormedRing 𝕜] {K : X → X → 𝕜} {n δ M r : ℝ} {C A : ℝ≥0}
    {μ ν : Measure X} {x₀ : X} {w g : X → 𝕜}
    (h : IsStandardKernel K n C δ)
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hw : AEStronglyMeasurable w μ) (hM : ∀ᵐ y ∂μ, ‖w y‖ ≤ M)
    (hw0 : ∀ᵐ y ∂μ, y ∈ ball x₀ (2 * r) → w y = 0) (hg : Integrable g ν)
    (hg0 : ∀ᵐ x ∂ν, x ∉ ball x₀ r → g x = 0) :
    Integrable (fun p : X × X ↦ (K p.1 p.2 - K x₀ p.2) * w p.2 * g p.1) (ν.prod μ) := by
  have := μ.isLocallyFiniteMeasure_of_measure_closedBall_lt_top fun ρ hρ ↦
    (hμ ρ hρ).trans_lt (by finiteness)
  constructor
  · -- `K` is continuous on `ball x₀ r ×ˢ (ball x₀ (2 * r))ᶜ`, outside which the product vanishes.
    set S : Set (X × X) := ball x₀ r ×ˢ (ball x₀ (2 * r))ᶜ
    have hS : MeasurableSet S := measurableSet_ball.prod measurableSet_ball.compl
    have hK : ContinuousOn (fun p : X × X ↦ K p.1 p.2 - K x₀ p.2) S := by
      refine (h.continuousOn_uncurry.mono ?_).sub
        (h.continuousOn_uncurry.comp (f := fun p : X × X ↦ (x₀, p.2)) (by fun_prop) ?_)
      · rintro ⟨x, y⟩ ⟨hx, hy⟩ (rfl : x = y)
        exact hy (ball_subset_ball (by linarith [pos_of_mem_ball hx]) hx)
      · rintro ⟨x, y⟩ ⟨hx, hy⟩ (hxy : x₀ = y)
        exact hy (hxy ▸ mem_ball_self (by linarith [pos_of_mem_ball hx]))
    refine ((((aestronglyMeasurable_indicator_iff hS).2 (hK.aestronglyMeasurable hS)).mul
      hw.comp_snd).mul hg.1.comp_fst).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw0,
      Measure.quasiMeasurePreserving_fst.ae hg0] with p hp₂ hp₁
    by_cases hp : p ∈ S
    · simp [hp]
    · obtain hx | hy := not_and_or.1 hp
      exacts [by simp [hp₁ hx], by simp [hp₂ (not_not.1 hy)]]
  · have hMw : ∀ᵐ y ∂μ, ‖w y‖ ≤ M.toNNReal * dist y x₀ ^ (0 : ℝ) := hM.mono fun y hy ↦ by
      rw [Real.rpow_zero, mul_one]
      exact hy.trans (Real.le_coe_toNNReal M)
    obtain ⟨D, hD, hle⟩ : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ x ∈ ball x₀ r,
        ∫⁻ y, ‖(K x y - K x₀ y) * w y * g x‖ₑ ∂μ ≤ D * ‖g x‖ₑ :=
      ⟨_, by finiteness, fun x hx ↦ (h.lintegral_enorm_sub_left_mul_mul_le le_rfl h.exponent_pos hμ
        hMw hw0 hx (g x)).trans_eq (mul_assoc _ _ _).symm⟩
    calc _ ≤ ∫⁻ x, ∫⁻ y, ‖(K x y - K x₀ y) * w y * g x‖ₑ ∂μ ∂ν := lintegral_prod_le _
      _ ≤ ∫⁻ x, D * ‖g x‖ₑ ∂ν := by
        refine lintegral_mono_ae (hg0.mono fun x hx ↦ ?_)
        by_cases hxr : x ∈ ball x₀ r
        · exact hle x hxr
        · simp [hx hxr]
      _ < ∞ := by
        rw [lintegral_const_mul' _ _ hD]
        exact ENNReal.mul_lt_top hD.lt_top hg.2

/-- **The tail in the pairing with `T1` is small.** Let `K` be a standard kernel with values in a
normed ring, not necessarily unital, that is a real normed space, and let
`μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`. Let `0 ≤ α < δ`. If, almost everywhere,
`‖w y‖ ≤ H * dist y x₀ ^ α` and `w = 0` on `ball x₀ (2 * r)`, and if `g` is integrable and vanishes
almost everywhere outside `ball x₀ r`, then
`‖∫ x, ∫ y, (K x y - K x₀ y) * w y * g x‖` is at most
`C * A * (2 ^ n / (2 ^ (δ - α) - 1)) * H * r ^ α * ∫ x, ‖g x‖`. -/
theorem norm_integral_integral_sub_left_mul_mul_le {X 𝕜 : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NonUnitalNormedRing 𝕜] [NormedSpace ℝ 𝕜]
    {K : X → X → 𝕜} {n δ α r : ℝ} {C A H : ℝ≥0} {μ ν : Measure X} {x₀ : X} {w g : X → 𝕜}
    (h : IsStandardKernel K n C δ) (hα₀ : 0 ≤ α) (hα : α < δ)
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hw : ∀ᵐ y ∂μ, ‖w y‖ ≤ H * dist y x₀ ^ α)
    (hw0 : ∀ᵐ y ∂μ, y ∈ ball x₀ (2 * r) → w y = 0) (hg : Integrable g ν)
    (hg0 : ∀ᵐ x ∂ν, x ∉ ball x₀ r → g x = 0) :
    ‖∫ x, ∫ y, (K x y - K x₀ y) * w y * g x ∂μ ∂ν‖ ≤
      C * A * (2 ^ n / (2 ^ (δ - α) - 1)) * H * r ^ α * ∫ x, ‖g x‖ ∂ν := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (hg0.mono fun x hx ↦ ?_)
  by_cases hxr : x ∈ ball x₀ r
  swap
  · simp [hx hxr]
  have hr : 0 < r := pos_of_mem_ball hxr
  have hle := h.lintegral_enorm_sub_left_mul_mul_le hα₀ hα hμ hw hw0 hxr (g x)
  set c : ℝ := 2 ^ n / (2 ^ (δ - α) - 1)
  have hcr : 0 ≤ c * r ^ α := mul_nonneg (div_nonneg (by positivity)
    (sub_nonneg.2 (Real.one_le_rpow one_le_two (sub_nonneg.2 hα.le)))) (by positivity)
  calc ‖∫ y, (K x y - K x₀ y) * w y * g x ∂μ‖ =
        ‖∫ y, (K x y - K x₀ y) * w y * g x ∂μ‖ₑ.toReal := (toReal_eNorm _).symm
    _ ≤ (C * A * ENNReal.ofReal (c * r ^ α) * (H * ‖g x‖ₑ)).toReal :=
        ENNReal.toReal_mono (by finiteness) ((eNorm_integral_le_lintegral_eNorm _).trans hle)
    _ = C * A * c * H * r ^ α * ‖g x‖ := by
        simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hcr, toReal_eNorm]
        ring

end IsStandardKernel

end TauCeti
