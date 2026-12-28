/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex powers with an oscillatory exponential factor

The bound separates radial decay from exponential decay along a vertical contour.
-/

public section

open scoped Real

namespace Complex

/-- A lower bound on the modulus controls complex powers with nonpositive real exponent
multiplied by an oscillatory exponential. -/
theorem norm_cpow_mul_exp_mul_I_le_of_le_norm {κ : ℝ} {d z : ℂ} {r : ℝ}
    (hd : d.re ≤ 0) (hr : 0 < r) (hrz : r ≤ ‖z‖) :
    ‖z ^ d * cexp (κ * z * I)‖ ≤
      Real.exp (π * |d.im|) * r ^ d.re * Real.exp (-κ * z.im) := by
  have hexp : ((κ : ℂ) * z * I).re = -κ * z.im := by simp [mul_re, mul_im]
  rw [norm_mul, norm_exp, hexp, mul_comm (Real.exp (π * _))]
  refine mul_le_mul_of_nonneg_right ((norm_cpow_le_mul_exp z d).trans ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hrz hd) (Real.exp_pos _).le

end Complex
