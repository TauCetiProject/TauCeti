/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Statistics.Bayes.Leapfrog.Derivative
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Examples: the derivative of the leapfrog step

* For the harmonic oscillator, `g = id` on `ℝ`, the derivative of the leapfrog step has the matrix
  with rows `(1 - h² / 2, h)` and `(-h + h³ / 4, 1 - h² / 2)`.
* The explicit Euler step `(q + h p, p - h q)` for the same system has determinant `1 + h²`, so it
  does not preserve area, unlike the leapfrog step.
* For the rotation `g q = i q` of the plane `ℂ`, whose derivative is not symmetric, the leapfrog
  step still has determinant `1`, but it is not symplectic: with `h = 1` it changes the value of
  the symplectic form on the tangent vectors `(1, 0)` and `(i, 0)` from `0` to `9 / 4`. The symmetry
  hypothesis of `TauCeti.stdSymplecticForm_fderiv_leapfrogStep` cannot be dropped.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Examples 3.1 and 3.3.
-/

public section

open ContinuousLinearMap Complex

namespace TauCeti.Examples.Leapfrog

/-- The derivative of the leapfrog step for the harmonic oscillator. -/
theorem fderiv_leapfrogStep_id_apply (h : ℝ) (z u : ℝ × ℝ) :
    fderiv ℝ (leapfrogStep id h) z u =
      ((1 - h ^ 2 / 2) * u.1 + h * u.2, (-h + h ^ 3 / 4) * u.1 + (1 - h ^ 2 / 2) * u.2) := by
  rw [fderiv_leapfrogStep_apply differentiableAt_id differentiableAt_id]
  ext <;> simp <;> ring

/-- The explicit Euler step for the harmonic oscillator has determinant `1 + h²`. -/
theorem det_explicitEuler (h : ℝ) :
    ((fst ℝ ℝ ℝ + h • snd ℝ ℝ ℝ).prod (snd ℝ ℝ ℝ - h • fst ℝ ℝ ℝ)).det = 1 + h ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- The leapfrog step for a rotation of the plane has determinant `1`. -/
theorem det_fderiv_leapfrogStep_I_mul (z : ℂ × ℂ) :
    (fderiv ℝ (leapfrogStep (fun q : ℂ ↦ I * q) 1) z).det = 1 :=
  det_fderiv_leapfrogStep (by fun_prop) (by fun_prop)

/-- The symplectic form vanishes on the tangent vectors `(1, 0)` and `(i, 0)`. -/
theorem stdSymplecticForm_one_I : stdSymplecticForm ((1, 0) : ℂ × ℂ) (I, 0) = 0 := by
  simp

/-- The leapfrog step for a rotation of the plane is not symplectic: the symplectic form of the
images of `(1, 0)` and `(i, 0)` is `9 / 4`. -/
theorem stdSymplecticForm_fderiv_leapfrogStep_I_mul (z : ℂ × ℂ) :
    stdSymplecticForm (fderiv ℝ (leapfrogStep (fun q : ℂ ↦ I * q) 1) z (1, 0))
      (fderiv ℝ (leapfrogStep (fun q : ℂ ↦ I * q) 1) z (I, 0)) = 9 / 4 := by
  have hg (x : ℂ) : HasFDerivAt (fun q : ℂ ↦ I * q) (ContinuousLinearMap.mul ℝ ℂ I) x :=
    (ContinuousLinearMap.mul ℝ ℂ I).hasFDerivAt
  rw [fderiv_leapfrogStep_apply (hg _).differentiableAt (hg _).differentiableAt,
    fderiv_leapfrogStep_apply (hg _).differentiableAt (hg _).differentiableAt, (hg _).fderiv,
    (hg _).fderiv]
  simp [Complex.inner]
  norm_num

end TauCeti.Examples.Leapfrog
