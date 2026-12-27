/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# The heat kernel on the line as a Gaussian density

On the line the heat kernel `K₁` at time one is the density of the Gaussian law `N(0, 2)`, so the
Cauchy heat potential `u(t, x) = ∫ K₁(y) g(x - √t y) dy` is the expectation `E g(x - √t Y)` for a
random variable `Y` with law `N(0, 2)`. Facts on Gaussian densities, such as completing the square
in a product of two densities and the moment generating function, become facts on the heat kernel.

## Main declarations

* `TauCeti.heatKernel_real_eq_gaussianPDFReal`: on the line `K_t` is the density of `N(0, 2t)`, and
  `TauCeti.heatKernel_real_sub_eq_gaussianPDFReal`: `y ↦ K_t(x - y)` is the density of `N(x, 2t)`.
* `TauCeti.heatKernel_real_sub_mul_heatKernel_sub`: the product `K_s(x - y) K_t(y - z)` as
  `K_{s+t}(x - z)` times a heat kernel in `y`, and
  `TauCeti.lintegral_enorm_heatKernel_real_sub_mul_heatKernel_sub_sq`: its `L²` norm.
* `TauCeti.integral_heatKernel_real_sub_mul_exp`: the heat flow of an exponential function.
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

/-- On the line `y ↦ K_t(x - y)` is the density of the Gaussian law `N(x, 2t)`. -/
theorem heatKernel_real_sub_eq_gaussianPDFReal (t : ℝ≥0) (x y : ℝ) :
    heatKernel (t : ℝ) (x - y) = gaussianPDFReal x (2 * t) y := by
  rw [← heatKernel_neg, neg_sub, heatKernel_real_eq_gaussianPDFReal, gaussianPDFReal_sub, zero_add]

/-- **Completing the square in a product of heat kernels on the line.** The product
`K_s(x - y) K_t(y - z)` equals `K_{s+t}(x - z) K_{st/(s+t)}(m - y)` with
`m = (t x + s z) / (s + t)`. For `s, t > 0` the second factor is, as a function of `y`, the density
of a Brownian bridge from `z` to `x` at one time. If `s ≤ 0` or `t ≤ 0`, both sides are zero by
convention. -/
theorem heatKernel_real_sub_mul_heatKernel_sub (s t x y z : ℝ) :
    heatKernel s (x - y) * heatKernel t (y - z) =
      heatKernel (s + t) (x - z) *
        heatKernel (s * t / (s + t)) ((t * x + s * z) / (s + t) - y) := by
  -- at nonpositive times one factor on each side vanishes
  by_cases h : 0 < s ∧ 0 < t
  swap
  · have hl : heatKernel s (x - y) * heatKernel t (y - z) = 0 := by
      rcases not_and_or.1 h with h | h <;> simp [not_lt.1 h]
    rcases le_or_gt (s + t) 0 with hst | hst
    · simp [hl, hst]
    · have : s * t / (s + t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by by_contra! hpos; rcases mul_pos_iff.1 hpos with h' | h' <;> grind) hst.le
      simp [hl, this]
  obtain ⟨hs, ht⟩ := h
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have hu : ((s : ℝ) * t / (s + t)) = ((s * t / (s + t) : ℝ≥0) : ℝ) := by push_cast; rfl
  rw [hu, ← NNReal.coe_add]
  simp only [heatKernel_real_sub_eq_gaussianPDFReal,
    Probability.gaussianPDFReal_mul_gaussianPDFReal]
  have h₀ : (s + t : ℝ) ≠ 0 := by positivity
  congr 2
  · ring
  · push_cast
    field_simp
  · rw [← NNReal.coe_inj]
    push_cast
    field_simp

/-- The squared `L²` norm in `y` of the product `K_s(x - y) K_t(y - z)` of heat kernels on the line
is `K_{s+t}(x - z)²` times `(8π s t / (s + t))^(-1/2)`. If `s ≤ 0` or `t ≤ 0`, both sides are zero
by convention. -/
theorem lintegral_enorm_heatKernel_real_sub_mul_heatKernel_sub_sq (s t x z : ℝ) :
    ∫⁻ y, ‖heatKernel s (x - y) * heatKernel t (y - z)‖ₑ ^ 2 =
      ‖heatKernel (s + t) (x - z)‖ₑ ^ 2 *
        ENNReal.ofReal (√(4 * π * (2 * (s * t / (s + t)))))⁻¹ := by
  simp only [heatKernel_real_sub_mul_heatKernel_sub s t, eNorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  rcases le_or_gt (s * t / (s + t)) 0 with h | h
  · simp [h, sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * π)
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two h))]
  · rw [lintegral_enorm_heatKernel_sub_sq h, heatKernel_real_zero]

/-- **The heat flow of an exponential function.** For `t > 0`,
`∫ K_t(x - y) exp (b y) dy = exp (b x + b² t)`. -/
theorem integral_heatKernel_real_sub_mul_exp {t : ℝ} (ht : 0 < t) (b x : ℝ) :
    ∫ y, heatKernel t (x - y) * exp (b * y) = exp (b * x + b ^ 2 * t) := by
  lift t to ℝ≥0 using ht.le
  have hv : 2 * t ≠ 0 := by simpa using ht.ne'
  have h := congrFun (mgf_fun_id_gaussianReal (μ := x) (v := 2 * t)) b
  rw [mgf, integral_gaussianReal_eq_integral_smul hv] at h
  simp only [smul_eq_mul] at h
  simp only [heatKernel_real_sub_eq_gaussianPDFReal, h]
  congr 1
  push_cast
  ring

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
