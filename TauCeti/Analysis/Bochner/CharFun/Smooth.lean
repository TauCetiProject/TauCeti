/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.L1Space.CenteredMoment
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.Topology.Circle.Metric

/-!
# Smoothness of characteristic-function inversion densities

Polynomially weighted integrability of a characteristic function gives differentiability of
its inversion density. This transfers Mathlib's Fourier differentiation theorem to the
characteristic-function convention with kernel `exp (-i t x)`, rather than `exp (-2πi t x)`.
In particular, integrability at every natural weight gives a smooth density for a finite
measure with integrable characteristic function.

The proof uses `VectorFourier.contDiff_fourierIntegral` with the rescaled bilinear pairing,
so no regularity of the characteristic function itself is required.

The first weight also gives explicit constants. If `t ↦ |t| ‖φ(t)‖` is integrable, then the
inversion density `g` is Lipschitz with constant `(2π)⁻¹ ∫ |t| ‖φ(t)‖ dt`, and the mass that a
finite measure gives to an interval `[u, v]`, `u ≤ v`, is `(v - u) g(u)` up to
`(4π)⁻¹ (∫ |t| ‖φ(t)‖ dt) (v - u)²`.

## Main results

* `MeasureTheory.Measure.contDiff_charFunDensity`: smoothness of the inversion density.
* `MeasureTheory.Measure.lipschitzWith_charFunDensity`: a Lipschitz constant for it.
* `MeasureTheory.Measure.abs_measureReal_Icc_sub_mul_charFunDensity_le`: the mass of an interval,
  with an error quadratic in its length.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley (1971), Section XV.3.
-/

public section

noncomputable section

open Complex Set
open scoped Real

namespace MeasureTheory.Measure

/-- If the characteristic function is integrable with polynomial weights through order `N`,
its inversion density is `C^N`. Taking `N = ∞` gives smoothness. -/
theorem contDiff_charFunDensity {μ : Measure ℝ} {N : ℕ∞}
    (h : ∀ n : ℕ, n ≤ N → Integrable (fun t : ℝ ↦ ‖t‖ ^ n * ‖charFun μ t‖)) :
    ContDiff ℝ N (charFunDensity μ) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (2 * π)⁻¹ • ContinuousLinearMap.mul ℝ ℝ
  have hL (t x : ℝ) : L.toLinearMap₁₂ t x = (2 * π)⁻¹ * (t * x) := by
    simp [L]
  have heq : charFunDensity μ = fun x ↦ (2 * π)⁻¹ *
      (VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
        (charFun μ) x).re := by
    ext x
    rw [charFunDensity_def, VectorFourier.fourierIntegral]
    congr 2
    apply integral_congr_ae
    filter_upwards with t
    simp only [hL, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
    congr 2
    push_cast
    field_simp
  rw [heq]
  exact contDiff_const.mul
    (Complex.reCLM.contDiff.comp (VectorFourier.contDiff_fourierIntegral L h))

variable {μ : Measure ℝ}

/-- The increment in `x` of the integrand of the inversion density. -/
private theorem norm_cexp_mul_charFun_sub_le (μ : Measure ℝ) (x y t : ℝ) :
    ‖cexp (-(t * x * I)) * charFun μ t - cexp (-(t * y * I)) * charFun μ t‖ ≤
      ‖t‖ * ‖charFun μ t‖ * |x - y| := by
  rw [← sub_mul, norm_mul, mul_right_comm ‖t‖]
  gcongr
  have h := TauCeti.lipschitzWith_one_circleExp.dist_le_mul (-(t * x)) (-(t * y))
  rw [Circle.dist_eq_norm_coe_sub, Circle.coe_exp, Circle.coe_exp, NNReal.coe_one, one_mul,
    Real.dist_eq, neg_sub_neg, ← mul_sub, abs_mul, abs_sub_comm y x] at h
  simpa using h

/-- The inversion integral converges absolutely if `t ↦ |t| ‖φ(t)‖` is integrable. -/
private theorem integrable_charFun_of_integrable_norm_mul
    (h : Integrable fun t : ℝ ↦ ‖t‖ * ‖charFun μ t‖) : Integrable (charFun μ) :=
  have hφ : Continuous (charFun μ) := TauCeti.continuous_charFun_of_opensMeasurableSpace
  (hφ.locallyIntegrable 0).integrable_of_integrable_dist_mul_norm hφ.aestronglyMeasurable
    (by simpa using h)

/-- **The inversion density is Lipschitz.** If `t ↦ |t| ‖φ(t)‖` is integrable, where `φ` is the
characteristic function of `μ`, then the inversion density of `μ` is Lipschitz with constant
`(2π)⁻¹ ∫ |t| ‖φ(t)‖ dt`. -/
theorem lipschitzWith_charFunDensity (h : Integrable fun t : ℝ ↦ ‖t‖ * ‖charFun μ t‖) :
    LipschitzWith (Real.toNNReal ((2 * π)⁻¹ * ∫ t, ‖t‖ * ‖charFun μ t‖)) (charFunDensity μ) := by
  have hφ := integrable_charFun_of_integrable_norm_mul h
  refine LipschitzWith.of_dist_le' fun x y ↦ ?_
  have hsub : charFunDensity μ x - charFunDensity μ y = (2 * π)⁻¹ *
      (∫ t : ℝ, (cexp (-(t * x * I)) * charFun μ t - cexp (-(t * y * I)) * charFun μ t)).re := by
    rw [integral_sub ((integrable_cexp_mul_charFun_iff x).2 hφ)
      ((integrable_cexp_mul_charFun_iff y).2 hφ), Complex.sub_re, mul_sub, charFunDensity_def,
      charFunDensity_def]
  rw [Real.dist_eq, Real.dist_eq, hsub, abs_mul, abs_of_pos (by positivity), mul_assoc,
    ← integral_mul_const]
  gcongr
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le (h.mul_const _)
    (.of_forall fun t ↦ norm_cexp_mul_charFun_sub_le μ x y t))

/-- **The mass of a short interval.** Let `μ` be a finite measure on `ℝ` with characteristic
function `φ` and inversion density `g`, and suppose that `t ↦ |t| ‖φ(t)‖` is integrable. Then for
`u ≤ v` the mass `μ [u, v]` differs from `(v - u) g(u)` by at most
`(4π)⁻¹ (∫ |t| ‖φ(t)‖ dt) (v - u)²`. -/
theorem abs_measureReal_Icc_sub_mul_charFunDensity_le [IsFiniteMeasure μ]
    (h : Integrable fun t : ℝ ↦ ‖t‖ * ‖charFun μ t‖) {u v : ℝ} (huv : u ≤ v) :
    |μ.real (Icc u v) - (v - u) * charFunDensity μ u| ≤
      (4 * π)⁻¹ * (∫ t, ‖t‖ * ‖charFun μ t‖) * (v - u) ^ 2 := by
  have hφ := integrable_charFun_of_integrable_norm_mul h
  have hmass : μ.real (Icc u v) = ∫ x in u..v, charFunDensity μ x := by
    conv_lhs => rw [eq_withDensity_charFunDensity hφ]
    rw [TauCeti.MeasureTheory.measureReal_withDensity_ofReal (.of_forall charFunDensity_nonneg)
      measurableSet_Icc.nullMeasurableSet continuous_charFunDensity.aemeasurable,
      TauCeti.intervalIntegral.integral_Icc_eq_intervalIntegral huv]
  have hlip := (lipschitzWith_charFunDensity h).lipschitzOnWith (s := uIcc u v)
    |>.norm_intervalIntegral_sub_smul_le
  rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs, smul_eq_mul, ← hmass] at hlip
  refine hlip.trans_eq ?_
  field_simp
  ring

end MeasureTheory.Measure
