/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal
public import TauCeti.Analysis.Convolution.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Spatial dilation of the heat convolution
-/

public section

namespace TauCeti

open MeasureTheory ContinuousLinearMap Filter
open scoped Convolution ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {r t c : ℝ}

/-- A spatial dilation of the data by `r` replaces heat time `t` by `r²t` in the
representative of the output. -/
theorem coeFn_heatConvolutionL_of_ae_eq_comp_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hpq : p ≤ q) (hr : 0 < r)
    {f g : Lp F p (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ c • f (r • x)) :
    heatConvolutionL hpq t g =ᵐ[volume] fun x ↦ c • heatConvolutionL hpq (r ^ 2 * t) f (r • x) := by
  by_cases ht : 0 < t
  swap
  · rw [heatConvolutionL_of_nonpos hpq (le_of_not_gt ht),
      heatConvolutionL_of_nonpos hpq
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt ht))]
    exact Lp.coeFn_zero_ae_eq_comp_smul hr.ne' c
  have hk (z : E) : heatKernel t z = r ^ Module.finrank ℝ E • heatKernel (r ^ 2 * t) (r • z) := by
    rw [heatKernel_mul_eq_mul_heatKernel_smul (sq_nonneg r), Real.sqrt_sq hr.le,
      inv_smul_smul₀ hr.ne', smul_eq_mul, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  filter_upwards [coeFn_heatConvolutionL hpq ht g,
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp
      (coeFn_heatConvolutionL hpq (mul_pos (sq_pos_of_pos hr) ht) f)] with x hx hy
  rw [hx, convolution_comp_dilation (lsmul ℝ ℝ) hr _ c hk hg x]
  dsimp only [Function.comp_apply] at hy
  rw [hy]
  congr 1
  field_simp

end TauCeti
