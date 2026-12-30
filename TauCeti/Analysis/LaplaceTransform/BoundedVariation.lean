/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.JordanTest
import TauCeti.Analysis.LaplaceTransform.TruncatedInversion
import TauCeti.Topology.EMetricSpace.BoundedVariation.OneSidedLimits

/-!
# Two-sided Laplace inversion at a point of bounded variation

If `u ↦ e^{-cu} g(u)` is integrable and `g` has bounded variation near `u₀`, the symmetric
vertical truncations of the inverse two-sided Laplace integral of `g` on the line `Re s = c`
converge to the mean `(g(u₀⁻) + g(u₀⁺)) / 2` of the one-sided limits of `g`. By
`TauCeti.intervalIntegral_bilateralLaplace_eq_fourier` the truncations are `e^{cu₀}` times
truncated Fourier inversion of `h(u) = e^{-cu} g(u)` at `u₀`, so Jordan's test
`MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier_of_boundedVariationOn`
applies: `h` has bounded variation near `u₀` because `u ↦ e^{-cu}` is smooth, and its one-sided
limits at `u₀` are `e^{-cu₀}` times those of `g`. Neither continuity at `u₀` nor integrability of
the transform on the line is assumed.

## Main results

* `TauCeti.tendsto_truncated_laplaceInv_of_boundedVariationOn`: two-sided Laplace inversion at a
  point of bounded variation.

## References

The transfer from Fourier inversion follows Robby Sneiderman's bilateral Laplace inversion in the
Prime Number Theorem and more project, `PrimeNumberTheoremAnd/LaplaceInversion.lean`
(<https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>, revision `19a7a38`), as adapted in
`TauCeti.Analysis.LaplaceTransform.Dini`.
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped FourierTransform Topology

namespace TauCeti

/-- **Two-sided Laplace inversion at a point of bounded variation.** If `u ↦ e^{-cu} g(u)` is
integrable and `g` has bounded variation on `[u₀ - δ, u₀ + δ]` for some `δ > 0`, then the
symmetric truncations of the inverse two-sided Laplace integral of `g` on the line `Re s = c`
converge to the mean of the one-sided limits of `g` at `u₀`. -/
theorem tendsto_truncated_laplaceInv_of_boundedVariationOn {g : ℝ → ℂ} {c : ℝ}
    (hg : Integrable fun u : ℝ ↦ (Real.exp (-c * u) : ℂ) * g u) {u₀ δ : ℝ} (hδ : 0 < δ)
    (hbv : BoundedVariationOn g (Icc (u₀ - δ) (u₀ + δ))) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
        ∫ y in -T..T, (∫ u : ℝ, cexp (-(((c : ℂ) + y * I) * u)) * g u) *
          cexp (((c : ℂ) + y * I) * u₀))
      atTop (𝓝 ((Function.leftLim g u₀ + Function.rightLim g u₀) / 2)) := by
  set w : ℝ → ℝ := fun u ↦ Real.exp (-c * u)
  have hh : Integrable fun u : ℝ ↦ w u • g u := by
    simpa only [Complex.real_smul] using hg
  have hw : BoundedVariationOn w (Icc (u₀ - δ) (u₀ + δ)) := by
    have := (show ContDiffOn ℝ 1 w (uIcc (u₀ - δ) (u₀ + δ)) by
      fun_prop).absolutelyContinuousOnInterval.boundedVariationOn
    rwa [uIcc_of_le (by linarith)] at this
  have hbvh : BoundedVariationOn (fun u ↦ w u • g u) (Icc (u₀ - δ) (u₀ + δ)) :=
    hw.bilinear_comp hbv (ContinuousLinearMap.lsmul ℝ ℝ)
  have hwc : Continuous w := by fun_prop
  have hleft : Function.leftLim (fun u ↦ w u • g u) u₀ = w u₀ • Function.leftLim g u₀ :=
    leftLim_eq_of_tendsto (((hwc.tendsto u₀).mono_left nhdsWithin_le_nhds).smul
      (hbv.tendsto_leftLim_of_mem_nhdsLT (mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self u₀ hδ))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))))))
  have hright : Function.rightLim (fun u ↦ w u • g u) u₀ = w u₀ • Function.rightLim g u₀ :=
    rightLim_eq_of_tendsto (((hwc.tendsto u₀).mono_left nhdsWithin_le_nhds).smul
      (hbv.tendsto_rightLim_of_mem_nhdsGT (mem_of_superset
        (Ioo_mem_nhdsGT (lt_add_of_pos_right u₀ hδ))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith))))))
  -- Fourier inversion of `u ↦ e^{-cu} g(u)` at `u₀`, along the heights `T / 2π`
  have hF := ((hh.tendsto_intervalIntegral_fourierInv_fourier_of_boundedVariationOn hδ
    hbvh).comp (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * π))).const_smul
      (Real.exp (c * u₀))
  have hlim : Real.exp (c * u₀) • ((2 : ℝ)⁻¹ • (Function.leftLim (fun u ↦ w u • g u) u₀ +
      Function.rightLim (fun u ↦ w u • g u) u₀)) =
      (Function.leftLim g u₀ + Function.rightLim g u₀) / 2 := by
    have hexp : Real.exp (c * u₀) * 2⁻¹ * w u₀ = 2⁻¹ := by
      have h1 : Real.exp (c * u₀) * w u₀ = 1 := by
        rw [← Real.exp_add, show c * u₀ + -c * u₀ = 0 by ring, Real.exp_zero]
      rw [mul_right_comm, h1, one_mul]
    rw [hleft, hright, ← smul_add, smul_smul, smul_smul, hexp, Complex.real_smul]
    push_cast
    ring
  rw [hlim] at hF
  refine hF.congr fun T ↦ ?_
  simp only [Function.comp_apply, id]
  rw [← intervalIntegral_bilateralLaplace_eq_fourier, Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [smul_eq_mul, neg_mul]
  rw [mul_comm]

end TauCeti
