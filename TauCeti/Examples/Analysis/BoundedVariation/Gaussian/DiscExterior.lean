/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.LipschitzDomain
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Checks: the Gaussian perimeter of the exterior of a disc

The exterior `{z : ℂ | r < ‖z‖}` of a disc of radius `r > 0` is an unbounded Lipschitz domain which
is not convex, so its Gaussian perimeter is the integral of the Gaussian density over the circle
`‖z‖ = r`, where the density is `(2π)⁻¹ e^{−r²/2}`. The circle has length `2πr`, and
`P_γ = r e^{−r²/2}`. For `r = 1` this is `e^{−1/2}`, the Gaussian perimeter of the unit disc.
-/

public section

open MeasureTheory Metric Set Module

namespace TauCeti.Examples.GaussianPerimeterDiscExterior

/-- **The Gaussian perimeter of the exterior of a disc** of radius `r > 0` is `r e^{−r²/2}`. -/
theorem gaussianPerimeter_compl_closedBall {r : ℝ} (hr : 0 < r) :
    gaussianPerimeter (closedBall (0 : ℂ) r)ᶜ = ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) := by
  have hΩ : (closedBall (0 : ℂ) r)ᶜ.IsLipschitzDomain ℝ := by
    rw [← closure_ball _ hr.ne']
    exact (isLipschitzDomain_complexBall 0 r).compl_closure
  have hdim : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hΩ.gaussianPerimeter_eq_setLIntegral_frontier hdim.ge, frontier_compl,
    frontier_closedBall _ hr.ne', setLIntegral_congr_fun isClosed_sphere.measurableSet
      fun z hz => by rw [exp_neg_gaussianWeight_of_norm_eq (mem_sphere_zero_iff_norm.1 hz)],
    setLIntegral_const, hdim, Complex.euclideanHausdorffMeasure_sphere,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

end TauCeti.Examples.GaussianPerimeterDiscExterior
