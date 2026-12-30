/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.AsymptoticExactness
import TauCeti.Examples.Analysis.ODE.Adaptive.Convergence

/-!
# Examples: when the embedded error indicator fails

The equation is `y' = t (1 - t)`, with the solution `y = t² / 2 - t³ / 3` that starts at `0`.

* One Heun–Euler step of size `1` from `t = 0` has both outputs `0`, so its indicator is `0`. The
  exact value is `1 / 6`: a small indicator does not bound the error of either output.
* At `t = 1 / 2` the derivative of `y'` vanishes, and the indicator is `3 / 2` times the error of
  the lower output for every step size. So the hypothesis `v ≠ 0` of
  `TauCeti.heunEulerPair_asymptotically_exact` is needed.
-/

public section

namespace TauCeti.Examples.AsymptoticExactness

/-- The field `t (1 - t)`, which does not depend on the state. -/
def field (t _u : ℝ) : ℝ := t * (1 - t)

/-- The solution of `y' = t (1 - t)` with `y 0 = 0`. -/
noncomputable def solution (t : ℝ) : ℝ := t ^ 2 / 2 - t ^ 3 / 3

/-- The value of the field. -/
theorem field_def (t u : ℝ) : field t u = t * (1 - t) := (rfl)

/-- The value of the solution. -/
theorem solution_def (t : ℝ) : solution t = t ^ 2 / 2 - t ^ 3 / 3 := (rfl)

/-- The solution starts at `0`. -/
@[simp]
theorem solution_zero : solution 0 = 0 := by simp [solution_def]

/-- `TauCeti.Examples.AsymptoticExactness.solution` solves `y' = t (1 - t)`. -/
theorem isIntegralCurveOn_solution (s : Set ℝ) : IsIntegralCurveOn solution field s := by
  unfold solution field
  exact AdaptiveConvergence.isIntegralCurve_mul_one_sub.isIntegralCurveOn s

/-- **An indicator of `0` with a wrong result.** One Heun–Euler step of size `1` from `t = 0` has
the outputs `0` and `0` and the indicator `0`, while the exact value is `1 / 6`. -/
theorem indicator_eq_zero_and_solution_eq :
    heunEulerPair.lowOutput field 0 (solution 0) 1 = 0 ∧
      heunEulerPair.highOutput field 0 (solution 0) 1 = 0 ∧
      embeddedIndicator (heunEulerPair.lowOutput field 0 (solution 0) 1)
        (heunEulerPair.highOutput field 0 (solution 0) 1) = 0 ∧
      solution 1 = 1 / 6 := by
  norm_num [EmbeddedPair.highOutput_eq, field, solution]

/-- **The hypothesis `v ≠ 0` is needed.** At `t = 1 / 2` the derivative of `t (1 - t)` is `0`, and
the indicator is `3 / 2` times the error of the lower output, for every step size `h ≠ 0`. -/
theorem norm_indicator_div_norm_error_eq {h : ℝ} (hh : h ≠ 0) :
    ‖embeddedIndicator (heunEulerPair.lowOutput field (1 / 2) (solution (1 / 2)) h)
        (heunEulerPair.highOutput field (1 / 2) (solution (1 / 2)) h)‖ /
      ‖solution (1 / 2 + h) - heunEulerPair.lowOutput field (1 / 2) (solution (1 / 2)) h‖ =
        3 / 2 := by
  have h₁ : embeddedIndicator (heunEulerPair.lowOutput field (1 / 2) (solution (1 / 2)) h)
      (heunEulerPair.highOutput field (1 / 2) (solution (1 / 2)) h) = -(h ^ 3 / 2) := by
    simp [EmbeddedPair.highOutput_eq, field]
    ring
  have h₂ : solution (1 / 2 + h) - heunEulerPair.lowOutput field (1 / 2) (solution (1 / 2)) h =
      -(h ^ 3 / 3) := by
    simp [field, solution]
    ring
  have h₃ : -(h ^ 3 / 2) / -(h ^ 3 / 3) = 3 / 2 := by field
  rw [h₁, h₂, ← norm_div, h₃]
  norm_num

end TauCeti.Examples.AsymptoticExactness
