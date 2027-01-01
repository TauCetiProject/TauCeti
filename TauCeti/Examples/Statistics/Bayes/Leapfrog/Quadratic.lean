/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Statistics.Bayes.Leapfrog.Quadratic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples: the modified energy of the leapfrog step

* For the harmonic oscillator on `ℝ` and step size `1`, one step moves `(1, 0)` to `(1 / 2, -3 /
  4)`. The Hamiltonian goes from `1 / 2` to `13 / 32`, and the modified energy is `3 / 8` at both
  points.
* For step size `2` the modified energy is `p² / 2`. It bounds the momentum but not the position:
  the steps from `(0, 1)` alternate the sign of the momentum while the position grows linearly.
* For the rotation `A q = i q` of the plane `ℂ`, which is not symmetric, the modified energy changes
  from `-1 / 32` to `3 / 32` in one step of size `1 / 2`. The symmetry hypothesis of
  `LinearMap.IsSymmetric.quadraticModifiedEnergy_leapfrogStep` cannot be dropped.
-/

public section

open Complex LinearMap

namespace TauCeti.Examples.LeapfrogQuadratic

/-- One leapfrog step of size `1` for the harmonic oscillator. -/
theorem leapfrogStep_id_one :
    leapfrogStep (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 (1, 0) = (1 / 2, -3 / 4) := by
  ext <;> norm_num [leapfrogStep_apply]

/-- The Hamiltonian at the starting point is `1 / 2`. -/
theorem hamiltonian_start :
    hamiltonian (fun q : ℝ ↦ inner ℝ q ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) q) / 2) (1, 0) = 1 / 2 := by
  norm_num [hamiltonian_apply]

/-- The Hamiltonian after one step is `13 / 32`: the leapfrog step does not conserve it. -/
theorem hamiltonian_end :
    hamiltonian (fun q : ℝ ↦ inner ℝ q ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) q) / 2)
      (leapfrogStep (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 (1, 0)) = 13 / 32 := by
  rw [leapfrogStep_id_one]
  norm_num [hamiltonian_apply]

/-- The modified energy is `3 / 8` before and after the step. -/
theorem quadraticModifiedEnergy_start_end :
    quadraticModifiedEnergy (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 (1, 0) = 3 / 8 ∧
      quadraticModifiedEnergy (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 (1 / 2, -3 / 4) = 3 / 8 := by
  constructor <;> norm_num [quadraticModifiedEnergy_apply]

/-- For the harmonic oscillator and step size `2` the modified energy is `p² / 2`. -/
theorem quadraticModifiedEnergy_id_two (z : ℝ × ℝ) :
    quadraticModifiedEnergy (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 2 z = z.2 ^ 2 / 2 := by
  simp [quadraticModifiedEnergy_apply]
  ring

/-- For the harmonic oscillator and step size `2` the leapfrog trajectory from `(0, 1)` is
unbounded: its position after `n` steps has modulus `2 n`. -/
theorem iterate_leapfrogStep_id_two (n : ℕ) :
    (leapfrogStep (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 2)^[n] (0, 1) =
      ((-1 : ℝ) ^ (n + 1) * (2 * n), (-1 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext <;> simp [leapfrogStep_apply, pow_succ] <;> ring

/-- For a rotation of the plane the modified energy is not conserved: it goes from `-1 / 32` to
`3 / 32` in one leapfrog step of size `1 / 2`. -/
theorem quadraticModifiedEnergy_I :
    quadraticModifiedEnergy (LinearMap.mulLeft ℝ I) (1 / 2) (1, 0) = -1 / 32 ∧
      quadraticModifiedEnergy (LinearMap.mulLeft ℝ I) (1 / 2)
        (leapfrogStep (LinearMap.mulLeft ℝ I) (1 / 2) (1, 0)) = 3 / 32 := by
  constructor
  · norm_num [quadraticModifiedEnergy_apply, Complex.inner]
  · norm_num [quadraticModifiedEnergy_apply, leapfrogStep_apply, Complex.inner, Complex.sq_norm,
      Complex.normSq_apply]

end TauCeti.Examples.LeapfrogQuadratic
