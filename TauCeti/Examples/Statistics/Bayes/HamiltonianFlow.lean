/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
public import TauCeti.Statistics.Bayes.HamiltonianFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Examples: Hamilton's equations on the line

* For the harmonic oscillator `g q = q` on `ℝ` the flow is the rotation
  `TauCeti.oscillatorEvolution`.
* For the opposite sign `g q = -q` the curve `(cosh t, sinh t)` is a solution. Along it `q² + p²` is
  `cosh (2 t)`, which is not constant; the conserved Hamiltonian is `(p² - q²) / 2`.
* For `g = 0` the flow is the shear `(q + t p, p)`. The field is `1`-Lipschitz, but not
  `0`-Lipschitz: the constant `max 1 K` of `LipschitzWith.separableHamiltonianField` cannot be
  replaced by `K`.
-/

public section

open scoped NNReal

namespace TauCeti.Examples.HamiltonianFlow

/-- The flow of the harmonic oscillator is the rotation `oscillatorEvolution` of the phase plane. -/
theorem globalSolution_harmonicOscillator {K : ℝ≥0}
    (hv : LipschitzWith K (separableHamiltonianField fun q : ℝ ↦ q)) (z : ℝ × ℝ) (t : ℝ) :
    ODE.globalSolution (separableHamiltonianField fun q : ℝ ↦ q) hv z t =
      oscillatorEvolution t z := by
  have h := ODE.eq_globalSolution _ hv fun s ↦
    (hasDerivAt_oscillatorEvolution s z).congr_deriv
      (separableHamiltonianField_apply (fun q : ℝ ↦ q) _).symm
  rw [oscillatorEvolution_zero] at h
  exact (congrFun h t).symm

/-- With the opposite sign of the force, `(cosh t, sinh t)` solves Hamilton's equations. -/
theorem hasDerivAt_cosh_sinh (t : ℝ) :
    HasDerivAt (fun s ↦ (Real.cosh s, Real.sinh s))
      (separableHamiltonianField (fun q : ℝ ↦ -q) (Real.cosh t, Real.sinh t)) t := by
  simpa using HasDerivAt.prodMk (Real.hasDerivAt_cosh t) (Real.hasDerivAt_sinh t)

/-- The sum of squares `q² + p²` is not constant along the solution `(cosh t, sinh t)`. -/
theorem not_forall_cosh_sq_add_sinh_sq_eq :
    ¬ ∀ t : ℝ, Real.cosh t ^ 2 + Real.sinh t ^ 2 = Real.cosh 0 ^ 2 + Real.sinh 0 ^ 2 := fun h ↦ by
  have h₁ := h 1
  rw [← Real.cosh_two_mul, ← Real.cosh_two_mul] at h₁
  simpa using (Real.one_lt_cosh.2 two_ne_zero).ne' (by simpa using h₁)

/-- Without a force the flow is the shear `(q + t p, p)`. -/
theorem globalSolution_free {K : ℝ≥0}
    (hv : LipschitzWith K (separableHamiltonianField fun _ : ℝ ↦ 0)) (q p t : ℝ) :
    ODE.globalSolution (separableHamiltonianField fun _ : ℝ ↦ 0) hv (q, p) t = (q + t * p, p) := by
  have hγ (s : ℝ) : HasDerivAt (fun s ↦ (q + s * p, p))
      (separableHamiltonianField (fun _ : ℝ ↦ 0) (q + s * p, p)) s := by
    simpa using
      HasDerivAt.prodMk (((hasDerivAt_id s).mul_const p).const_add q) (hasDerivAt_const s p)
  simpa using (congrFun (ODE.eq_globalSolution _ hv hγ) t).symm

/-- Without a force the field `(q, p) ↦ (p, 0)` is not `0`-Lipschitz, although `g = 0` is. -/
theorem not_lipschitzWith_zero :
    ¬ LipschitzWith 0 (separableHamiltonianField fun _ : ℝ ↦ 0) := fun h ↦ by
  simpa [Prod.edist_eq] using h (0, 1) (0, 0)

end TauCeti.Examples.HamiltonianFlow
