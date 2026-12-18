/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Shifting a vertical line of integration without singularities

Let `F : ℂ → E`, with values in any complex normed space, be continuous on the closed strip
`d ≤ Re z ≤ c`, complex differentiable on the open strip, integrable on both boundary lines, and
such that the horizontal connectors `∫_d^c F(σ + iT) dσ` tend to `0` as `|T| → ∞`. Then
`∫_ℝ F(c + iy) dy = ∫_ℝ F(d + iy) dy`.

The proof applies Mathlib's Cauchy theorem for rectangles
(`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`) to
`[d, c] × [-T, T]` and lets `T → ∞`. Unlike the scalar line shift past isolated singularities in
`TauCeti.Analysis.Contour.Residue.VerticalLineShift`, no residues occur and the values of `F` may
lie in any complex normed space.

## Main results

* `TauCeti.Contour.integral_vertical_eq_of_differentiableOn`: the vertical line shift.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology

namespace TauCeti.Contour

/-- **Shifting a vertical line of integration without singularities.** Let `F : ℂ → E` be
continuous on the closed strip `d ≤ Re z ≤ c`, complex differentiable on the open strip, integrable
on both boundary lines, and with horizontal connectors `∫_d^c F(σ + iT) dσ` tending to `0` as
`|T| → ∞`. Then `∫_ℝ F(c + iy) dy = ∫_ℝ F(d + iy) dy`. The values of `F` may lie in any complex
normed space. -/
theorem integral_vertical_eq_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {c d : ℝ} (hdc : d ≤ c)
    (hFc : ContinuousOn F {z : ℂ | d ≤ z.re ∧ z.re ≤ c})
    (hFd : DifferentiableOn ℂ F {z : ℂ | d < z.re ∧ z.re < c})
    (hc : Integrable fun y : ℝ => F (c + y * I)) (hd : Integrable fun y : ℝ => F (d + y * I))
    (hhor : Tendsto (fun T : ℝ => ∫ σ : ℝ in d..c, F (σ + T * I)) (cocompact ℝ) (𝓝 0)) :
    ∫ y : ℝ, F (c + y * I) = ∫ y : ℝ, F (d + y * I) := by
  -- Cauchy's theorem on the rectangles `[d, c] × [-T, T]`.
  have hrect (T : ℝ) :
      I • ((∫ y : ℝ in (-T)..T, F (c + y * I)) - ∫ y : ℝ in (-T)..T, F (d + y * I)) =
        (∫ σ : ℝ in d..c, F (σ + T * I)) - ∫ σ : ℝ in d..c, F (σ + ((-T : ℝ) : ℂ) * I) := by
    have hre (T' : ℝ) (σ : ℝ) : ((σ : ℂ) + (T' : ℂ) * I).re = σ := by simp
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
      (d + ((-T : ℝ) : ℂ) * I) (c + T * I)
      (hFc.mono fun z hz => by
        rw [mem_reProdIm, hre, hre, uIcc_of_le hdc] at hz
        exact hz.1)
      (hFd.mono fun z hz => by
        rw [mem_reProdIm, hre, hre, min_eq_left hdc, max_eq_right hdc] at hz
        exact hz.1)
    simp only [hre, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at h
    rw [smul_sub]
    linear_combination (norm := module) h
  -- Let `T → ∞`: the vertical edges converge and the horizontal connectors vanish.
  have hlim : Tendsto (fun T : ℝ =>
      I • ((∫ y : ℝ in (-T)..T, F (c + y * I)) - ∫ y : ℝ in (-T)..T, F (d + y * I))) atTop
      (𝓝 (I • ((∫ y : ℝ, F (c + y * I)) - ∫ y : ℝ, F (d + y * I)))) :=
    ((intervalIntegral_tendsto_integral hc tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hd tendsto_neg_atTop_atBot tendsto_id)).const_smul I
  have hlim' : Tendsto (fun T : ℝ =>
      I • ((∫ y : ℝ in (-T)..T, F (c + y * I)) - ∫ y : ℝ in (-T)..T, F (d + y * I))) atTop
      (𝓝 0) := by
    refine Tendsto.congr (fun T => (hrect T).symm) ?_
    simpa using (hhor.mono_left atTop_le_cocompact).sub
      ((hhor.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot)
  have hEq := tendsto_nhds_unique hlim hlim'
  rwa [smul_eq_zero, or_iff_right I_ne_zero, sub_eq_zero] at hEq

end TauCeti.Contour
