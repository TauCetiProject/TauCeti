/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Statistics.Bayes.HamiltonianFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Examples: Hamilton's equations on the line

* For the harmonic oscillator `g q = q` on `ℝ` the flow is the rotation
  `(q cos t + p sin t, -q sin t + p cos t)`.
* For the opposite sign `g q = -q` the curve `(cosh t, sinh t)` is a solution. Along it `q² + p²` is
  `cosh (2 t)`, which is not constant; the conserved Hamiltonian is `(p² - q²) / 2`.
* For `g = 0` the flow is the shear `(q + t p, p)`. The field is `1`-Lipschitz, but not
  `0`-Lipschitz: the constant `max 1 K` of `LipschitzWith.hamiltonianField` cannot be replaced
  by `K`.
-/

public section

open scoped NNReal

namespace TauCeti.Examples.HamiltonianFlow

/-- The flow of the harmonic oscillator is a rotation of the phase plane. -/
theorem globalSolution_harmonicOscillator {K : ℝ≥0}
    (hv : LipschitzWith K (hamiltonianField fun q : ℝ ↦ q)) (q p t : ℝ) :
    ODE.globalSolution (hamiltonianField fun q : ℝ ↦ q) hv (q, p) t =
      (q * Real.cos t + p * Real.sin t, -q * Real.sin t + p * Real.cos t) := by
  have hγ (s : ℝ) : HasDerivAt
      (fun s ↦ (q * Real.cos s + p * Real.sin s, -q * Real.sin s + p * Real.cos s))
      (hamiltonianField (fun q : ℝ ↦ q)
        (q * Real.cos s + p * Real.sin s, -q * Real.sin s + p * Real.cos s)) s := by
    refine HasDerivAt.prodMk
      (((Real.hasDerivAt_cos s).const_mul q).add ((Real.hasDerivAt_sin s).const_mul p))
      (((Real.hasDerivAt_sin s).const_mul (-q)).add ((Real.hasDerivAt_cos s).const_mul p))
      |>.congr_deriv ?_
    ext
    · simp
    · simp
      ring
  simpa using (congrFun (ODE.eq_globalSolution _ hv hγ) t).symm

/-- With the opposite sign of the force, `(cosh t, sinh t)` solves Hamilton's equations. -/
theorem hasDerivAt_cosh_sinh (t : ℝ) :
    HasDerivAt (fun s ↦ (Real.cosh s, Real.sinh s))
      (hamiltonianField (fun q : ℝ ↦ -q) (Real.cosh t, Real.sinh t)) t := by
  simpa using HasDerivAt.prodMk (Real.hasDerivAt_cosh t) (Real.hasDerivAt_sinh t)

/-- Along `(cosh t, sinh t)` the sum of squares is `cosh (2 t)`, which is not constant. -/
theorem cosh_sq_add_sinh_sq (t : ℝ) :
    Real.cosh t ^ 2 + Real.sinh t ^ 2 = Real.cosh (2 * t) :=
  (Real.cosh_two_mul t).symm

/-- Without a force the flow is the shear `(q + t p, p)`. -/
theorem globalSolution_free {K : ℝ≥0}
    (hv : LipschitzWith K (hamiltonianField fun _ : ℝ ↦ 0)) (q p t : ℝ) :
    ODE.globalSolution (hamiltonianField fun _ : ℝ ↦ 0) hv (q, p) t = (q + t * p, p) := by
  have hγ (s : ℝ) : HasDerivAt (fun s ↦ (q + s * p, p))
      (hamiltonianField (fun _ : ℝ ↦ 0) (q + s * p, p)) s := by
    simpa using
      HasDerivAt.prodMk (((hasDerivAt_id s).mul_const p).const_add q) (hasDerivAt_const s p)
  simpa using (congrFun (ODE.eq_globalSolution _ hv hγ) t).symm

/-- Without a force the field `(q, p) ↦ (p, 0)` is not `0`-Lipschitz, although `g = 0` is. -/
theorem not_lipschitzWith_zero : ¬ LipschitzWith 0 (hamiltonianField fun _ : ℝ ↦ 0) := fun h ↦ by
  simpa [Prod.edist_eq] using h (0, 1) (0, 0)

end TauCeti.Examples.HamiltonianFlow
