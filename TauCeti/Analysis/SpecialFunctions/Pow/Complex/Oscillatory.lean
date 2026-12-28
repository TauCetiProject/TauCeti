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

/-- On `‖z‖ ≥ r > 0`, `‖z^{w-1} e^{iκz}‖ ≤ e^{π |Im w|} r^{Re w - 1} e^{-κ Im z}` when
`Re w ≤ 1`. -/
theorem norm_cpow_mul_exp_le {κ : ℝ} {w : ℂ} (hw : w.re ≤ 1) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hrz : r ≤ ‖z‖) :
    ‖z ^ (w - 1) * cexp (κ * z * I)‖ ≤
      Real.exp (π * |w.im|) * r ^ (w.re - 1) * Real.exp (-κ * z.im) := by
  have hpow := norm_cpow_le_mul_exp z (w - 1)
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hpow
  have hexp : ((κ : ℂ) * z * I).re = -κ * z.im := by simp [mul_re, mul_im]
  rw [norm_mul, norm_exp, hexp]
  calc ‖z ^ (w - 1)‖ * Real.exp (-κ * z.im) ≤
        (‖z‖ ^ (w.re - 1) * Real.exp (π * |w.im|)) * Real.exp (-κ * z.im) := by
        gcongr
    _ ≤ (r ^ (w.re - 1) * Real.exp (π * |w.im|)) * Real.exp (-κ * z.im) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hr hrz (by linarith)) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = _ := by ring

end Complex
