/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.BoundaryTransmission
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Limit
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The infinite-time reflection numerator

For a potential `q` square-integrable on `[0, ∞)` and `Im z > 0`, the scattering functions
`a(t, z)`, `b(t, z)` and the reflection ratio `ρ(t, z) = b(t, z) / a(t, z)` converge as `t → ∞`
to `a(∞, z)` (`TauCeti.diracScatteringALimit`) and `ρ(∞, z)` (`TauCeti.diracScatteringRhoLimit`).
This file adds the limit `b(∞, z) = ρ(∞, z) a(∞, z)` of the reflection numerator
(`TauCeti.diracScatteringBLimit`), so that `ρ(∞, ·) = b(∞, ·) / a(∞, ·)` everywhere, and proves
on the upper half-plane:

* `b(t, z) → b(∞, z)` (`TauCeti.tendsto_diracScatteringB`), and `b(∞, ·)` is holomorphic;
* `|a(∞, z)|² - |b(∞, z)|² ≥ 1`, hence `|b(∞, z)| < |a(∞, z)|` and `|ρ(∞, z)| < 1`
  (`TauCeti.one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq`,
  `TauCeti.norm_diracScatteringRhoLimit_lt_one`);
* for almost every `x ∈ ℝ`, `b(∞, ·)` has the nontangential limit `ρ*(x) a(∞, x)` through cones of
  every aperture, where `ρ*` is the boundary function of `ρ(∞, ·)` and `a(∞, x)` the boundary
  transmission (`TauCeti.ae_tendsto_nontangentialFilter_diracScatteringBLimit`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

/-- The infinite-time reflection numerator `b(∞, z) = ρ(∞, z) a(∞, z)`. For a potential
square-integrable on the positive half-line and `Im z > 0` it is the limit of `b(t, z)`
(`TauCeti.tendsto_diracScatteringB`). -/
def diracScatteringBLimit (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  diracScatteringRhoLimit q z * diracScatteringALimit q z

/-- The defining formula of `TauCeti.diracScatteringBLimit`. -/
theorem diracScatteringBLimit_def (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringBLimit q z = diracScatteringRhoLimit q z * diracScatteringALimit q z :=
  (rfl)

/-- The infinite-time reflection numerator of the zero potential is zero. -/
@[simp]
theorem diracScatteringBLimit_zero_potential (z : ℂ) : diracScatteringBLimit 0 z = 0 := by
  simp [diracScatteringBLimit_def]

/-- The infinite-time reflection ratio is `b(∞, z) / a(∞, z)`. -/
theorem diracScatteringRhoLimit_eq_div (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringRhoLimit q z = diracScatteringBLimit q z / diracScatteringALimit q z := by
  rw [diracScatteringBLimit_def, mul_div_cancel_right₀ _ (diracScatteringALimit_ne_zero q z)]

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- For a square-integrable potential and `Im z > 0`, `b(t, z) → b(∞, z)` as `t → ∞`. -/
theorem tendsto_diracScatteringB (hz : 0 < z.im) :
    Tendsto (fun t ↦ diracScatteringB q t z) atTop (𝓝 (diracScatteringBLimit q z)) := by
  refine ((tendsto_diracScatteringRho hq hz).mul (tendsto_diracScatteringA hq hz)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [diracScatteringRho_def, div_mul_cancel₀ _ (diracScatteringA_ne_zero_of_im_nonneg
    (hq.integrableOn_Icc_of_Ici one_le_two) ht hz.le)]

/-- For a square-integrable potential, `b(∞, ·)` is holomorphic on the upper half-plane. -/
theorem differentiableOn_diracScatteringBLimit :
    DifferentiableOn ℂ (diracScatteringBLimit q) {z | 0 < z.im} :=
  (differentiableOn_diracScatteringRhoLimit hq).mul (differentiableOn_diracScatteringALimit hq)

/-- For a square-integrable potential and `Im z > 0`, `|a(∞, z)|² - |b(∞, z)|² ≥ 1`. -/
theorem one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq (hz : 0 < z.im) :
    1 ≤ ‖diracScatteringALimit q z‖ ^ 2 - ‖diracScatteringBLimit q z‖ ^ 2 := by
  refine ge_of_tendsto (((tendsto_diracScatteringA hq hz).norm.pow 2).sub
    ((tendsto_diracScatteringB hq hz).norm.pow 2)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact one_le_norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq
    (hq.integrableOn_Icc_of_Ici one_le_two) ht hz.le

/-- For a square-integrable potential and `Im z > 0`, `|b(∞, z)| < |a(∞, z)|`. -/
theorem norm_diracScatteringBLimit_lt_norm_diracScatteringALimit (hz : 0 < z.im) :
    ‖diracScatteringBLimit q z‖ < ‖diracScatteringALimit q z‖ := by
  have h := one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq hq hz
  nlinarith [norm_nonneg (diracScatteringBLimit q z), norm_nonneg (diracScatteringALimit q z)]

/-- For a square-integrable potential, the non-linear Fourier transform has norm strictly less
than one on the upper half-plane. -/
theorem norm_diracScatteringRhoLimit_lt_one (hz : 0 < z.im) :
    ‖diracScatteringRhoLimit q z‖ < 1 := by
  rw [diracScatteringRhoLimit_eq_div, norm_div,
    div_lt_one (norm_pos_iff.2 (diracScatteringALimit_ne_zero q z))]
  exact norm_diracScatteringBLimit_lt_norm_diracScatteringALimit hq hz

/-- **Boundary values of the reflection numerator.** For a square-integrable potential, for almost
every `x`, `b(∞, ·)` tends to `ρ*(x) a(∞, x)` through every nontangential cone at `x`, where `ρ*` is
the boundary function of `ρ(∞, ·)` and `a(∞, x)` is the boundary transmission. -/
theorem ae_tendsto_nontangentialFilter_diracScatteringBLimit :
    ∀ᵐ x : ℝ, ∀ α : ℝ, Tendsto (diracScatteringBLimit q) (nontangentialFilter α x)
      (𝓝 (upperHalfPlaneBoundaryFun (diracScatteringRhoLimit q) x *
        diracScatteringABoundary q x)) := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun
      (differentiableOn_diracScatteringRhoLimit hq)
      (fun _ hz ↦ norm_diracScatteringRhoLimit_le_one hq hz),
    ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq] with x hρ ha α
  exact (hρ α).mul (ha.2 α)

end TauCeti
