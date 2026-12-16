/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multiplication by a complex number in real coordinates

The multiplication `w ↦ a w` of the plane by a complex number `a`, read in the real coordinates
`ℝ × ℝ ≃ ℂ` (`TauCeti.Complex.realChart`), is inverted by the division `w ↦ w / a` when `a ≠ 0`
(`TauCeti.Complex.realChart_mul_realChart_div`, `TauCeti.Complex.realChart_div_realChart_mul`),
and its derivative at every point sends `v` to the real coordinates of `a v`
(`TauCeti.Complex.fderiv_realChart_mul_apply`). These are the linear cases `c = 0` of the affine
maps `w ↦ c + a w` treated in `TauCeti.Analysis.Complex.RealChart`. After a differentiable map, the
derivative of `w ↦ c + a w` in real coordinates is multiplication by `a`
(`TauCeti.Complex.fderiv_realChart_add_mul_comp_apply`). The derivative of the inverse
affine map `w ↦ (w - c) / a` has norm at most a constant multiple of `‖a‖⁻¹`
(`TauCeti.Complex.norm_fderiv_realChart_sub_div_le`).
-/

public section

namespace TauCeti.Complex

variable {a : ℂ}

/-- In real coordinates, the division by `a ≠ 0` undoes the multiplication by `a`. -/
theorem realChart_mul_realChart_div (ha : a ≠ 0) (z : ℝ × ℝ) :
    realChart (fun w ↦ a * w) (realChart (fun w ↦ w / a) z) = z := by
  rw [realChart_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    mul_div_cancel₀ _ ha, ContinuousLinearEquiv.apply_symm_apply]

/-- In real coordinates, the multiplication by `a ≠ 0` undoes the division by `a`. -/
theorem realChart_div_realChart_mul (ha : a ≠ 0) (z : ℝ × ℝ) :
    realChart (fun w ↦ w / a) (realChart (fun w ↦ a * w) z) = z := by
  rw [realChart_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    mul_div_cancel_left₀ _ ha, ContinuousLinearEquiv.apply_symm_apply]

/-- In real coordinates, the multiplication by `a` has, at every point, the derivative that sends
`v` to the real coordinates of `a v`. -/
theorem fderiv_realChart_mul_apply (a : ℂ) (w v : ℝ × ℝ) :
    fderiv ℝ (realChart fun z ↦ a * z) w v =
      Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm v) :=
  fderiv_realChart_apply (by simpa using (hasDerivAt_id _).const_mul a) v

/-- After a map `g` differentiable at `x`, the derivative of the affine map `w ↦ c + a w` in real
coordinates is multiplication by `a`. -/
theorem fderiv_realChart_add_mul_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (c a : ℂ) (v : E) :
    fderiv ℝ (fun y ↦ realChart (fun w ↦ c + a * w) (g y)) x v =
      Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (fderiv ℝ g x v)) := by
  have hA := (hasDerivAt_const_mul (x := Complex.equivRealProdCLM.symm (g x)) a).const_add c
  rw [fderiv_fun_comp x (hasFDerivAt_realChart hA).differentiableAt hg,
    ContinuousLinearMap.comp_apply, fderiv_realChart_apply hA]

/-- In real coordinates, the affine map `w ↦ (w - c) / a` has at every point a derivative of norm
at most `‖a‖⁻¹` times the norms of the real coordinates `ℂ ≃ ℝ × ℝ` and of their inverse. -/
theorem norm_fderiv_realChart_sub_div_le (c a : ℂ) (z : ℝ × ℝ) :
    ‖fderiv ℝ (realChart fun w ↦ (w - c) / a) z‖ ≤
      ‖a‖⁻¹ * (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
        ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖) := by
  rw [(hasFDerivAt_realChart (((hasDerivAt_id' _).sub_const c).div_const a)).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)).trans_eq ?_
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton,
    norm_div, norm_one, one_div]
  ring

end TauCeti.Complex
