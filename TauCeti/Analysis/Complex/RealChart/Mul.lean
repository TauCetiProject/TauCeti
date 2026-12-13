/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multiplication by a complex number in real coordinates

The multiplication `w ↦ a w` of the plane by a complex number `a`, read in the real coordinates
`ℝ × ℝ ≃ ℂ` (`TauCeti.Complex.realChart`), is inverted by the division `w ↦ w / a` when `a ≠ 0`
(`TauCeti.Complex.realChart_mul_realChart_div`, `TauCeti.Complex.realChart_div_realChart_mul`),
and its derivative at every point sends `v` to the real coordinates of `a v`
(`TauCeti.Complex.fderiv_realChart_mul_apply`). These are the linear cases `c = 0` of the affine
maps `w ↦ c + a w` treated in `TauCeti.Analysis.Complex.RealChart`.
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

end TauCeti.Complex
