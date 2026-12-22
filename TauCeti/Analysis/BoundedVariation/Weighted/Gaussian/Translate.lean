/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The Gaussian measure of a translate is a smooth function of the translation

For a Lebesgue-measurable set `s` of a finite-dimensional real inner product space `E`, the
standard Gaussian measure `γ(x + s)` of its translate is a `C^∞` function of `x`
(`TauCeti.contDiff_measureReal_stdGaussian_vadd`), whatever the regularity of `s`. The function is
the convolution of the Gaussian density, the heat kernel at time `1/2`, with the indicator of `-s`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Convolution Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian density `e^{−W}` is the heat kernel at time `1/2`. -/
theorem heatKernel_one_half (y : E) : heatKernel (1 / 2) y = Real.exp (-gaussianWeight E y) := by
  rw [heatKernel_apply, exp_neg_gaussianWeight_of_norm_eq rfl]
  congr 2 <;> ring

/-- **Smoothness of the Gaussian measure of a translate.** For a Lebesgue-measurable set `s`, the
function `x ↦ γ(x + s)`, with `γ` the standard Gaussian measure, is `C^∞`. -/
theorem contDiff_measureReal_stdGaussian_vadd {s : Set E} (hs : NullMeasurableSet s) :
    ContDiff ℝ ∞ fun x : E => (stdGaussian E).real (x +ᵥ s) := by
  have h : (fun x : E => (stdGaussian E).real (x +ᵥ s)) =
      heatKernel (1 / 2) ⋆ (-s).indicator (fun _ => (1 : ℝ)) := by
    funext x
    rw [convolution_def, ← withDensity_exp_neg_gaussianWeight,
      MeasureTheory.measureReal_withDensity_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (hs.vadd x) continuous_exp_neg_gaussianWeight.aemeasurable,
      ← integral_indicator₀ (hs.vadd x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hmem : x - y ∈ -s ↔ y ∈ x +ᵥ s := by
      rw [mem_neg, neg_sub, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    by_cases hy : y ∈ x +ᵥ s
    · simp [hy, hmem.2 hy, ← heatKernel_one_half]
    · simp [hy, mt hmem.1 hy]
  rw [h]
  exact contDiff_heatKernel_convolution one_half_pos (M := 1) <| ae_of_all _ fun y => by
    by_cases hy : y ∈ -s <;> simp [hy]

end TauCeti
