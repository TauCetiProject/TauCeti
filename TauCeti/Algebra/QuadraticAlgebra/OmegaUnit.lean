/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The coordinate unit of a quadratic algebra

When the constant parameter is `-1`, `QuadraticAlgebra.omegaUnit` packages the coordinate
`ω` as a unit. Its inverse is the conjugate, by the norm identity
`QuadraticAlgebra.algebraMap_norm_eq_mul_star`.
-/

public section

namespace QuadraticAlgebra

/-- In `QuadraticAlgebra R (-1) b`, the coordinate `ω` times its conjugate is `1`. -/
@[simp] theorem omega_mul_star_eq_one {R : Type*} [CommRing R] (b : R) :
    (ω : QuadraticAlgebra R (-1) b) * star ω = 1 := by
  have hn : norm (ω : QuadraticAlgebra R (-1) b) = 1 := by simp [norm_def]
  rw [← algebraMap_norm_eq_mul_star, hn, map_one]

/-- The coordinate `ω` as a unit of `QuadraticAlgebra R (-1) b`, with inverse its conjugate. -/
def omegaUnit {R : Type*} [CommRing R] (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  Units.mkOfMulEqOne ω (star ω) (omega_mul_star_eq_one b)

/-- The underlying element of `omegaUnit b` is the coordinate `ω`. -/
@[simp] theorem val_omegaUnit {R : Type*} [CommRing R] (b : R) :
    (omegaUnit b : QuadraticAlgebra R (-1) b) = ω := by
  rw [omegaUnit, Units.val_mkOfMulEqOne]

/-- The inverse of `omegaUnit b` has underlying element `star ω`. -/
@[simp] theorem val_inv_omegaUnit {R : Type*} [CommRing R] (b : R) :
    (↑((omegaUnit b)⁻¹) : QuadraticAlgebra R (-1) b) = star ω :=
  Units.inv_eq_of_mul_eq_one_right (by rw [val_omegaUnit, omega_mul_star_eq_one])

end QuadraticAlgebra
