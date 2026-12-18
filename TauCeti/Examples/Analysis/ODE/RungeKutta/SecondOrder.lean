/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Checks for the defects of the explicit midpoint and explicit trapezoidal methods

These examples test `TauCeti.ButcherTableau.heun_defect_le` and
`TauCeti.ButcherTableau.explicitMidpoint_defect_le` on the equation `y' = t²` on `ℝ`, whose
solution through `y 0 = 0` is `y = t³ / 3`. The field does not depend on the state, so `L = 0`;
the derivative `y' r = r²` is `2`-Lipschitz on `[0, 1]`, and its derivative `y₂ r = 2 r` is
`2`-Lipschitz, so `M₂ = M₃ = 2`.

* The defect of Heun's method at `t = 0` is `h³ / 3 - h³ / 2 = -h³ / 6`, of absolute value
  `M₃ h³ / 12`.
* The defect of the explicit midpoint method at `t = 0` is `h³ / 3 - h³ / 4 = h³ / 12`, which is
  `M₃ h³ / 24`.

Both defect bounds are therefore attained, and exchanging the constants `1/12` and `1/24` would
make the bound for Heun's method false.
-/

public section

namespace TauCeti.Examples.SecondOrder

open TauCeti TauCeti.ButcherTableau Set

/-- The field `f r u = r²` on `ℝ`, independent of the state. -/
def sqField (r _ : ℝ) : ℝ := r ^ 2

/-- The curve `t ↦ t³ / 3` solves `y' = t²` on every set. -/
theorem isIntegralCurveOn_cube (s : Set ℝ) : IsIntegralCurveOn (fun r ↦ r ^ 3 / 3) sqField s :=
  fun r _ ↦ by
    simpa [sqField] using ((hasDerivAt_pow 3 r).div_const 3).hasDerivWithinAt

/-- The field `sqField` is `0`-Lipschitz in the state. -/
theorem lipschitzWith_sqField (r : ℝ) : LipschitzWith 0 (sqField r) :=
  LipschitzWith.const' _

/-- Along `t ↦ t³ / 3` the velocity `r ↦ r²` is `2`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_sq : LipschitzOnWith 2 (fun r ↦ sqField r (r ^ 3 / 3)) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx z hz ↦ ?_
  simp only [sqField, Real.dist_eq, NNReal.coe_ofNat]
  rw [show x ^ 2 - z ^ 2 = (x + z) * (x - z) by ring, abs_mul,
    abs_of_nonneg (by linarith [hx.1, hz.1])]
  gcongr
  linarith [hx.2, hz.2]

/-- The velocity `r ↦ r²` has derivative `2 r`. -/
theorem hasDerivWithinAt_sq (s : Set ℝ) (r : ℝ) :
    HasDerivWithinAt (fun r ↦ sqField r (r ^ 3 / 3)) (2 * r) s r := by
  simpa [sqField] using (hasDerivAt_pow 2 r).hasDerivWithinAt

/-- The second derivative `r ↦ 2 r` is `2`-Lipschitz. -/
theorem lipschitzOnWith_two_mul (s : Set ℝ) : LipschitzOnWith 2 (fun r : ℝ ↦ 2 * r) s := by
  refine (LipschitzWith.of_dist_le_mul fun x z ↦ ?_).lipschitzOnWith
  simp [Real.dist_eq, ← mul_sub, abs_mul]

/-- The defect of Heun's method for `y' = t²` along `t ↦ t³ / 3` at `t = 0` is `-h³ / 6`. -/
theorem heun_defect_sqField (h : ℝ) :
    oneStepDefect (heun.increment sqField) (fun r ↦ r ^ 3 / 3) 0 h = -(h ^ 3 / 6) := by
  simp [oneStepDefect_def, sqField]
  ring

/-- The defect of the explicit midpoint method for `y' = t²` along `t ↦ t³ / 3` at `t = 0` is
`h³ / 12`. -/
theorem explicitMidpoint_defect_sqField (h : ℝ) :
    oneStepDefect (explicitMidpoint.increment sqField) (fun r ↦ r ^ 3 / 3) 0 h = h ^ 3 / 12 := by
  simp [oneStepDefect_def, sqField]
  ring

/-- The bound of `TauCeti.ButcherTableau.heun_defect_le` on `[0, 1]`, with `L = 0` and
`M₂ = M₃ = 2`, is `h³ / 6`, and it is attained at `t = 0`. -/
example {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    ‖oneStepDefect (heun.increment sqField) (fun r ↦ r ^ 3 / 3) 0 h‖ = h ^ 3 / 6 ∧
      ‖oneStepDefect (heun.increment sqField) (fun r ↦ r ^ 3 / 3) 0 h‖ ≤
        ((2 : NNReal) / 12 + (0 : NNReal) * (2 : NNReal) / 4) * h ^ 3 := by
  refine ⟨?_, heun_defect_le (isIntegralCurveOn_cube _) (fun r _ ↦ lipschitzWith_sqField r)
    lipschitzOnWith_sq (fun r _ ↦ hasDerivWithinAt_sq _ r) (lipschitzOnWith_two_mul _) le_rfl hh
    (by simpa using h1)⟩
  rw [heun_defect_sqField, norm_neg, Real.norm_of_nonneg (by positivity)]

/-- The bound of `TauCeti.ButcherTableau.explicitMidpoint_defect_le` on `[0, 1]`, with `L = 0`
and `M₂ = M₃ = 2`, is `h³ / 12`, and it is attained at `t = 0`. -/
example {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    ‖oneStepDefect (explicitMidpoint.increment sqField) (fun r ↦ r ^ 3 / 3) 0 h‖ = h ^ 3 / 12 ∧
      ‖oneStepDefect (explicitMidpoint.increment sqField) (fun r ↦ r ^ 3 / 3) 0 h‖ ≤
        ((2 : NNReal) / 24 + (0 : NNReal) * (2 : NNReal) / 8) * h ^ 3 := by
  refine ⟨?_, explicitMidpoint_defect_le (isIntegralCurveOn_cube _)
    (fun r _ ↦ lipschitzWith_sqField r) lipschitzOnWith_sq (fun r _ ↦ hasDerivWithinAt_sq _ r)
    (lipschitzOnWith_two_mul _) le_rfl hh (by simpa using h1)⟩
  rw [explicitMidpoint_defect_sqField, Real.norm_of_nonneg (by positivity)]

/-- The explicit midpoint method has the Lipschitz constant `L + (h / 2) L²` of Mirzaei 2024,
Example 2.3, and the same constant as Heun's method. -/
example (L h : ℝ) :
    explicitMidpoint.explicitLipschitzConst L h = L + h / 2 * L ^ 2 ∧
      explicitMidpoint.explicitLipschitzConst L h = heun.explicitLipschitzConst L h := by
  rw [explicitLipschitzConst_explicitMidpoint, explicitLipschitzConst_heun]
  exact ⟨by ring, rfl⟩

end TauCeti.Examples.SecondOrder
