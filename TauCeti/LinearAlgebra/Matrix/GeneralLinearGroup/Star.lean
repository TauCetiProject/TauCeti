/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The determinant of the conjugate transpose of an invertible matrix

Over a commutative star ring, the conjugate transpose `star g` of an invertible matrix `g` has
determinant `star (det g)`, so a congruence `g* J g` has determinant `det g · conj(det g) · det J`.

## Main results

* `Matrix.GeneralLinearGroup.det_star`: `det (star g) = star (det g)`.
* `Matrix.GeneralLinearGroup.det_star_mul_map_mul`: for a ring homomorphism `f`,
  `det (g* f(J) g) = det g · conj(det g) · f(det J)`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The determinant of the conjugate transpose `star g` of an invertible matrix `g` is the
conjugate `star (det g)` of its determinant. -/
@[simp] theorem det_star (g : GL n R) :
    GeneralLinearGroup.det (star g) = star (GeneralLinearGroup.det g) :=
  Units.ext (by simp [Units.coe_star, star_eq_conjTranspose, det_conjTranspose])

/-- The congruence `g* f(J) g` of the image of a matrix `J` under a ring homomorphism `f` by an
invertible matrix `g` has determinant `det g · conj(det g) · f(det J)`. -/
theorem det_star_mul_map_mul {S : Type*} [CommRing S] (f : S →+* R) (g : GL n R)
    (J : Matrix n n S) :
    (star (g : Matrix n n R) * J.map f * g).det =
      (GeneralLinearGroup.det g : R) * star (GeneralLinearGroup.det g : R) * f J.det := by
  rw [det_mul, det_mul, star_eq_conjTranspose, det_conjTranspose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, val_det_apply]
  ring

end Matrix.GeneralLinearGroup
