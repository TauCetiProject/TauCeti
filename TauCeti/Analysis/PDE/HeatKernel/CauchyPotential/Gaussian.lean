/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Cauchy heat potential on the line as a Gaussian expectation

On the line the heat kernel `K₁` at time one is the density of the Gaussian law `N(0, 2)`, so the
Cauchy heat potential `u(t, x) = ∫ K₁(y) g(x - √t y) dy` is the expectation `E g(x - √t Y)` for a
random variable `Y` with law `N(0, 2)`.

## Main declarations

* `TauCeti.heatKernel_real_eq_gaussianPDFReal`: on the line `K_t` is the density of `N(0, 2t)`.
* `TauCeti.heatKernel_half_eq_gaussianPDFReal`: `K_(v/2)` is the density of `N(0, v)`.
* `TauCeti.heatCauchyPotential_eq_integral_gaussianReal`: on the line the Cauchy heat potential
  is the expectation `E g(x - √t Y)` for `Y` with law `N(0, 2)`.
-/

public section

namespace TauCeti

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-- On the line the heat kernel `K_t` is the density of the Gaussian law `N(0, 2t)`. This is the
one-dimensional form, for `gaussianPDFReal` on `ℝ`, of
`TauCeti.Probability.multivariateGaussianPDFReal_smul_one` on `EuclideanSpace ℝ ι`. -/
theorem heatKernel_real_eq_gaussianPDFReal (t : ℝ≥0) (y : ℝ) :
    heatKernel (t : ℝ) y = gaussianPDFReal 0 (2 * t) y := by
  have hc : (4 * π * t) ^ (-(1 : ℝ) / 2) = (√(2 * π * ((2 * t : ℝ≥0) : ℝ)))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, rpow_neg (by positivity), ← sqrt_eq_rpow]
    congr 2
    push_cast
    ring
  rw [heatKernel_real_apply, gaussianPDFReal, hc]
  congr 2
  push_cast
  ring

/-- On the line the heat kernel `K_(v/2)` is the density of the Gaussian law `N(0, v)`. For `v ≤ 0`
both sides are `0` by convention. -/
theorem heatKernel_half_eq_gaussianPDFReal (v y : ℝ) :
    heatKernel (v / 2) y = gaussianPDFReal 0 v.toNNReal y := by
  rcases le_or_gt v 0 with hv | hv
  · simp [heatKernel_real_of_nonpos (by linarith : v / 2 ≤ 0), toNNReal_of_nonpos hv]
  · have h := heatKernel_real_eq_gaussianPDFReal (v.toNNReal / 2) y
    rwa [NNReal.coe_div, coe_toNNReal _ hv.le, NNReal.coe_ofNat,
      mul_div_cancel₀ _ two_ne_zero] at h

/-- On the line the Cauchy heat potential is a Gaussian expectation:
`u(t, x) = E g(x - √t Y)` for `Y` with law `N(0, 2)`, whose density is the heat kernel `K₁`. -/
theorem heatCauchyPotential_eq_integral_gaussianReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) (t x : ℝ) :
    heatCauchyPotential g t x = ∫ y, g (x - √t * y) ∂gaussianReal 0 2 := by
  rw [heatCauchyPotential_def, integral_gaussianReal_eq_integral_smul two_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hK := heatKernel_real_eq_gaussianPDFReal 1 y
  rw [NNReal.coe_one, mul_one] at hK
  simp only [hK, smul_eq_mul]

end TauCeti
