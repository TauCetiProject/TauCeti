/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Solvability
public import TauCeti.Examples.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Checks for the solvability of the stage equations

These examples test the constants of `TauCeti.ButcherTableau.existsUnique_isStage` and
`TauCeti.ButcherTableau.norm_increment_sub_le` on the one-stage tableau
`TauCeti.implicitEuler`, `A = (1)`, `b = (1)`, `c = (1)`, whose absolute row sum is `α = 1`.

* On `f t u = L u` over `ℝ`, with `0 ≤ h` and `h L < 1`, the increments at `y` and `y'` differ by
  exactly `L / (1 - h L) |y - y'|`, so the Lipschitz constant `L (∑ i, |b i|) / (1 - |h| L α)` is
  attained. The smallness condition is sharp for this tableau: at `h L = 1` there is no stage
  vector for `y ≠ 0` (`TauCeti.Examples.ButcherTableau.implicitEuler_not_isStage_linear`).
* On the nonlinear field `f t u = sin u`, which is `1`-Lipschitz, the stage equation
  `k = sin (y + h k)` has exactly one solution for every `|h| < 1`.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau
open scoped NNReal

/-- On `f t u = L u` with `0 ≤ h` and `h L < 1`, the Lipschitz bound
`TauCeti.ButcherTableau.norm_increment_sub_le` for `implicitEuler` with `α = 1` is an equality. -/
theorem implicitEuler_norm_increment_sub_linear_eq (L : ℝ≥0) {h : ℝ} (hh : 0 ≤ h)
    (hhL : h * L < 1) (t y y' : ℝ) :
    ‖implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y h -
        implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y' h‖ =
      L * (∑ i, |implicitEuler.b i|) / (1 - |h| * L * 1) * ‖y - y'‖ := by
  have hpos : 0 < 1 - h * L := sub_pos.mpr hhL
  simp only [increment_def, implicitEuler_stages_linear _ t _ h hhL.ne, Fin.sum_univ_one,
    implicitEuler_b, Matrix.cons_val_fin_one, one_smul, abs_one, mul_one, abs_of_nonneg hh,
    Real.norm_eq_abs]
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hpos, NNReal.abs_eq]
  ring

/-- The hypotheses of `TauCeti.ButcherTableau.norm_increment_sub_le` hold for `implicitEuler` on
`f t u = L u` with `|h| L < 1`, so the bound applies. -/
example (L : ℝ≥0) {h : ℝ} (hhL : |h| * L < 1) (t y y' : ℝ) :
    ‖implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y h -
        implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y' h‖ ≤
      L * (∑ i, |implicitEuler.b i|) / (1 - |h| * L * 1) * ‖y - y'‖ :=
  norm_increment_sub_le implicitEuler_sum_abs_A_le
    (fun _ ↦ by simpa using lipschitzWith_smul (β := ℝ) (L : ℝ)) (by simpa using hhL) t y y'

/-- On the nonlinear field `f t u = sin u` the stage equation `k = sin (y + h k)` of
`implicitEuler` has exactly one solution for `|h| < 1`. -/
theorem existsUnique_isStage_implicitEuler_sin {h : ℝ} (hh : |h| < 1) (t y : ℝ) :
    ∃! k, implicitEuler.IsStage (fun _ u ↦ Real.sin u) t y h k :=
  existsUnique_isStage implicitEuler_sum_abs_A_le (fun _ ↦ Real.lipschitzWith_sin)
    (by simpa using hh) t y

end TauCeti.Examples.ButcherTableau
