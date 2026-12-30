/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.TwistedAverage
public import TauCeti.Probability.StationaryProcess.UnitaryGroup

/-!
# Checks: spectral measures of orbits of the circle flow

Under the translation flow of the circle `ℝ/ℤ`, the mode `e_n(x) = exp (2πinx)` of `L²` satisfies
`U_t e_n = exp (2πint) e_n`, so its orbit is the tone of frequency `n` and its spectral measure is
`δ_n` (`Int.spectralMeasure_circleFlow_mode`). In angular frequency this is `δ_{2πn}`.
-/

public section

noncomputable section

open Complex MeasureTheory Real

namespace TauCeti.Examples

open TauCeti.Semigroups.StronglyContinuousGroup TwistedAverageCircleChecks

/-- Under the translation flow of the circle, the orbit of the mode `e_n` has spectral measure
`δ_n`. -/
@[simp]
theorem _root_.Int.spectralMeasure_circleFlow_mode (n : ℤ) :
    spectralMeasure (fun t ↦ circleFlow t (mode n)) = Measure.dirac (n : ℝ) := by
  have h := (circleFlow_isUnitary.spectralMeasure_orbit_eq_smul_dirac_iff (mode n) n).2
    (mode_mem_eigenspace n)
  simpa [(AddCircle.orthonormal_fourier (T := 1)).1 n] using h

-- In angular frequency the spectral measure of `e_n` is `δ_{2πn}`.
example (n : ℤ) :
    (spectralMeasure fun t ↦ circleFlow t (mode n)).map (2 * π * ·) =
      Measure.dirac (2 * π * n) :=
  circleFlow.map_spectralMeasure_orbit _ (inner_koopmanGroup_fourierLp_eq_charFun n)

-- The projection of `e_n` onto the eigenspace of its own frequency has squared norm `δ_n({n}) = 1`.
example (n : ℤ) :
    ‖(circleFlow.eigenspace circleFlow_isUnitary.isComplexLinear (2 * π * n)).starProjection
      (mode n)‖ ^ 2 = 1 := by
  rw [← circleFlow_isUnitary.measureReal_spectralMeasure_orbit_singleton,
    n.spectralMeasure_circleFlow_mode]
  simp

end TauCeti.Examples
