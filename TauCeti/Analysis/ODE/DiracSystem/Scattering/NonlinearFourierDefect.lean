/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NonlinearFourier
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Limit

/-!
# The defect of the non-linear Fourier transform on the boundary

For a potential `q` square-integrable on `[0, ∞)`, the inequality
`|a(∞, z)|² - |b(∞, z)|² ≥ 1` of the upper half-plane passes to the nontangential boundary values
`a(∞, x)` (`TauCeti.diracScatteringABoundary`) and `b(∞, x) = q^*(x) a(∞, x)`, where `q^*` is the
boundary function of the non-linear Fourier transform (`TauCeti.diracNonlinearFourierBoundary`).
For almost every real `x` this gives:

* `|a(∞, x)|² (1 - |q^*(x)|²) ≥ 1`
  (`TauCeti.ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub`);
* `|q^*(x)| < 1` (`TauCeti.ae_norm_diracNonlinearFourierBoundary_lt_one`);
* `0 ≤ -log(1 - |q^*(x)|²) ≤ 2 log |a(∞, x)|`
  (`TauCeti.ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le`).

With the non-linear Plancherel inequality `∫ log |a(∞, x)| dx ≤ (π/2) ‖q‖²`
(`TauCeti.integral_log_norm_diracScatteringABoundary_le`), the defect `-log(1 - |q^*|²)` is
integrable with `∫ -log(1 - |q^*(x)|²) dx ≤ π ‖q‖²`
(`TauCeti.integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq`,
`TauCeti.integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le`). Equality, which
needs `|a(∞, x)|² - |b(∞, x)|² = 1` almost everywhere, is the non-linear Plancherel identity.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology Real

namespace TauCeti

variable {q : ℝ → ℂ}

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- For a square-integrable potential and almost every real `x`,
`|a(∞, x)|² (1 - |q^*(x)|²) ≥ 1`: the boundary form of `|a(∞, z)|² - |b(∞, z)|² ≥ 1`. -/
theorem ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub :
    ∀ᵐ x : ℝ, 1 ≤ ‖diracScatteringABoundary q x‖ ^ 2 *
      (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) := by
  filter_upwards [ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq,
    ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary hq] with x ha hρ
  have := nontangentialFilter_neBot one_pos x
  have hlim : Tendsto (fun z ↦ ‖diracScatteringALimit q z‖ ^ 2 - ‖diracScatteringBLimit q z‖ ^ 2)
      (nontangentialFilter 1 x) (𝓝 (‖diracScatteringABoundary q x‖ ^ 2 -
        ‖diracNonlinearFourierBoundary q x * diracScatteringABoundary q x‖ ^ 2)) := by
    refine ((ha.2 1).norm.pow 2).sub (((hρ 1).mul (ha.2 1)).norm.pow 2 |>.congr fun z ↦ ?_)
    rw [diracScatteringBLimit_def]
  have hle : 1 ≤ ‖diracScatteringABoundary q x‖ ^ 2 -
      ‖diracNonlinearFourierBoundary q x * diracScatteringABoundary q x‖ ^ 2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos] with z hz
    exact one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq hq hz.1
  rw [norm_mul, mul_pow] at hle
  linarith

/-- For a square-integrable potential, the boundary function of the non-linear Fourier transform
has `|q^*(x)| < 1` for almost every `x`. -/
theorem ae_norm_diracNonlinearFourierBoundary_lt_one :
    ∀ᵐ x : ℝ, ‖diracNonlinearFourierBoundary q x‖ < 1 := by
  filter_upwards [ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub hq] with x hx
  by_contra h
  have h0 : 1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (diracNonlinearFourierBoundary q x)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖diracScatteringABoundary q x‖) h0]

/-- For a square-integrable potential and almost every real `x`,
`0 ≤ -log(1 - |q^*(x)|²) ≤ 2 log |a(∞, x)|`. -/
theorem ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le :
    ∀ᵐ x : ℝ, 0 ≤ -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) ∧
      -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) ≤
        2 * Real.log ‖diracScatteringABoundary q x‖ := by
  filter_upwards [ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub hq,
    ae_norm_diracNonlinearFourierBoundary_lt_one hq] with x hx hlt
  set D := 1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2
  set A := ‖diracScatteringABoundary q x‖
  have hD : 0 < D := by
    have := pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
    linarith
  have hD1 : D ≤ 1 := by
    have := sq_nonneg ‖diracNonlinearFourierBoundary q x‖
    linarith
  have hA : 0 < A ^ 2 :=
    zero_lt_one.trans_le (hx.trans (mul_le_of_le_one_right (sq_nonneg A) hD1))
  refine ⟨neg_nonneg.2 (Real.log_nonpos hD.le hD1), ?_⟩
  have hlog := Real.log_le_log one_pos hx
  rw [Real.log_one, Real.log_mul hA.ne' hD.ne', Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- For a square-integrable potential, the defect `-log(1 - |q^*|²)` of the boundary function of
the non-linear Fourier transform is integrable on `ℝ`. -/
theorem integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq :
    Integrable (fun x ↦ -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2)) := by
  refine ((integrable_log_norm_diracScatteringABoundary hq).const_mul 2).mono' ?_ ?_
  · exact (Real.measurable_log.comp_aemeasurable (aemeasurable_const.sub
      ((aestronglyMeasurable_diracNonlinearFourierBoundary hq).aemeasurable.norm.pow_const
        2))).neg.aestronglyMeasurable
  · filter_upwards [ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2

/-- **The non-linear Plancherel inequality for the boundary function.** For a potential
square-integrable on `[0, ∞)`, `∫_ℝ -log(1 - |q^*(x)|²) dx ≤ π ∫₀^∞ |q|²`. -/
theorem integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le :
    ∫ x, -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) ≤
      π * ∫ s in Ioi 0, ‖q s‖ ^ 2 := by
  calc ∫ x, -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2)
      ≤ ∫ x, 2 * Real.log ‖diracScatteringABoundary q x‖ :=
        integral_mono_ae (integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq hq)
          ((integrable_log_norm_diracScatteringABoundary hq).const_mul 2)
          ((ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq).mono fun _ hx ↦ hx.2)
    _ = 2 * ∫ x, Real.log ‖diracScatteringABoundary q x‖ := integral_const_mul _ _
    _ ≤ 2 * (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2) := by
        gcongr
        exact integral_log_norm_diracScatteringABoundary_le hq
    _ = π * ∫ s in Ioi 0, ‖q s‖ ^ 2 := by ring

end TauCeti
