/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
public import TauCeti.Analysis.Convolution.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Spatial dilation of the Oseen convolution
-/

public section

namespace TauCeti

open MeasureTheory ContinuousLinearMap Filter
open scoped Convolution ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {r t c : ℝ}

/-- For the Oseen operator, spatial dilation of the data introduces one extra factor of
`r`, in addition to the time change `t ↦ r²t`. -/
theorem coeFn_oseenConvolutionL_of_ae_eq_comp_smul (hpq : p ≤ q) (hr : 0 < r)
    {f g : Lp (E →L[ℝ] E) p (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ c • f (r • x)) :
    oseenConvolutionL hpq t g =ᵐ[volume] fun x ↦
      (c * r) • oseenConvolutionL hpq (r ^ 2 * t) f (r • x) := by
  by_cases ht : 0 < t
  swap
  · rw [oseenConvolutionL_of_nonpos hpq (le_of_not_gt ht),
      oseenConvolutionL_of_nonpos hpq
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt ht))]
    exact Lp.coeFn_zero_ae_eq_comp_smul hr.ne' (c * r)
  have hk (z : E) : oseenKernel t z =
      r ^ (Module.finrank ℝ E + 1) • oseenKernel (r ^ 2 * t) (r • z) := by
    rw [oseenKernel_sq_mul_smul hr ht, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hr.ne')]
  filter_upwards [coeFn_oseenConvolutionL hpq ht g,
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp
      (coeFn_oseenConvolutionL hpq (mul_pos (sq_pos_of_pos hr) ht) f)] with x hx hy
  have he := convolution_comp_dilation (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E))
    (k := oseenKernel t) (k' := oseenKernel (r ^ 2 * t)) (g := (g : E → E →L[ℝ] E))
    (f := (f : E → E →L[ℝ] E)) hr _ c hk hg x
  rw [hx, he]
  dsimp only [Function.comp_apply] at hy
  rw [hy]
  congr 1
  rw [pow_succ]
  field_simp

end TauCeti
