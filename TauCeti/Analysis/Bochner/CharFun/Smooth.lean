/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Fourier.FirstMoment
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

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

/-- **The inversion density is Lipschitz.** If `t ↦ |t| ‖φ(t)‖` is integrable, where `φ` is the
characteristic function of `μ`, then the inversion density of `μ` is Lipschitz with constant
`(2π)⁻¹ ∫ |t| ‖φ(t)‖ dt`. -/
theorem lipschitzWith_charFunDensity (h : Integrable fun t : ℝ ↦ ‖t‖ * ‖charFun μ t‖) :
    LipschitzWith (Real.toNNReal ((2 * π)⁻¹ * ∫ t, ‖t‖ * ‖charFun μ t‖)) (charFunDensity μ) := by
  have hsmul (v : ℝ) : ‖v‖ * ‖charFun μ ((-2 * π) • v)‖ =
      (2 * π)⁻¹ * (‖(-2 * π) • v‖ * ‖charFun μ ((-2 * π) • v)‖) := by
    rw [norm_smul, norm_mul, norm_neg, Real.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
    field_simp
  -- The substitution `t = -2πv` in the first moment.
  have hint : Integrable fun v : ℝ ↦ ‖v‖ * ‖charFun μ ((-2 * π) • v)‖ := by
    simpa only [hsmul] using (h.comp_smul TauCeti.neg_two_pi_ne_zero).const_mul (2 * π)⁻¹
  have hmoment : ∫ v : ℝ, ‖v‖ * ‖charFun μ ((-2 * π) • v)‖ =
      (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ t, ‖t‖ * ‖charFun μ t‖) := by
    simp only [hsmul]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun t : ℝ ↦ ‖t‖ * ‖charFun μ t‖)]
    simp [abs_of_pos Real.pi_pos]
  refine LipschitzWith.of_dist_le' fun x y ↦ ?_
  rw [Real.dist_eq, charFunDensity_eq_re_fourierInv, charFunDensity_eq_re_fourierInv,
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans
    ((Real.norm_fourierInv_sub_fourierInv_le hint x y).trans_eq ?_)
  rw [hmoment, dist_eq_norm]
  field_simp

/-- **The mass of a short interval.** Let `μ` be a finite measure on `ℝ` with characteristic
function `φ` and inversion density `g`, and suppose that `t ↦ |t| ‖φ(t)‖` is integrable. Then for
`u ≤ v` the mass `μ [u, v]` differs from `(v - u) g(u)` by at most
`(4π)⁻¹ (∫ |t| ‖φ(t)‖ dt) (v - u)²`. -/
theorem abs_measureReal_Icc_sub_mul_charFunDensity_le [IsFiniteMeasure μ]
    (h : Integrable fun t : ℝ ↦ ‖t‖ * ‖charFun μ t‖) {u v : ℝ} (huv : u ≤ v) :
    |μ.real (Icc u v) - (v - u) * charFunDensity μ u| ≤
      (4 * π)⁻¹ * (∫ t, ‖t‖ * ‖charFun μ t‖) * (v - u) ^ 2 := by
  have hφ := h.integrable_charFun_of_norm_mul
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
