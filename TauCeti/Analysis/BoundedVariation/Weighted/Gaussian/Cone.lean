/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Translation
import TauCeti.Analysis.PDE.HeatKernel.DilationInvariant

/-!
# The Gaussian measure of a translated cone

Let `γ` be the standard Gaussian measure of a finite-dimensional real inner product space `E` and
`s` a cone, that is `c • s = s` for every `c > 0`. The function `f(x) = γ(x + s)` satisfies

`Δ f(x) = −D f(x) x`

(`TauCeti.laplacian_measureReal_stdGaussian_vadd_of_smul_eq`). It is the heat flow at time `1/2` of
the indicator of `−s` (`TauCeti.measureReal_stdGaussian_vadd_eq_heatKernel_convolution`), which is
invariant under dilations, so this is
`TauCeti.fderiv_add_laplacian_heatKernel_convolution_eq_zero`.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set
open scoped Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian measure of a translated cone.** If `s` is Lebesgue measurable and `c • s = s`
for every `c > 0`, then `f(x) = γ(x + s)` satisfies `Δ f(x) = −D f(x) x`. -/
theorem laplacian_measureReal_stdGaussian_vadd_of_smul_eq {s : Set E} (hs : NullMeasurableSet s)
    (hcone : ∀ c : ℝ, 0 < c → c • s = s) (x : E) :
    Δ (fun y : E => (stdGaussian E).real (y +ᵥ s)) x =
      -fderiv ℝ (fun y : E => (stdGaussian E).real (y +ᵥ s)) x x := by
  have hmem (c : ℝ) (hc : 0 < c) (y : E) : c • y ∈ -s ↔ y ∈ -s := by
    rw [Set.mem_neg, Set.mem_neg, ← smul_neg]
    conv_lhs => rw [← hcone c hc]
    exact smul_mem_smul_set_iff₀ hc.ne' s (-y)
  have h := fderiv_add_laplacian_heatKernel_convolution_eq_zero (t := 1 / 2) one_half_pos (M := 1)
    (g := (-s).indicator fun _ : E => (1 : ℝ))
    (ae_of_all _ fun y => by by_cases hy : y ∈ -s <;> simp [hy])
    (fun c hc y => by
      by_cases hy : y ∈ -s
      · rw [indicator_of_mem hy, indicator_of_mem ((hmem c hc y).2 hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt (hmem c hc y).1 hy)]) x
  rw [mul_one_div_cancel two_ne_zero, one_smul] at h
  rw [measureReal_stdGaussian_vadd_eq_heatKernel_convolution hs]
  exact eq_neg_of_add_eq_zero_right h

end TauCeti
