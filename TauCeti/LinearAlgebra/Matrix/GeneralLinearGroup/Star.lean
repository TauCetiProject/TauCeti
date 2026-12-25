/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The conjugate transpose of an invertible matrix

Over a commutative star ring, the conjugate transpose `star g` of an invertible matrix `g` has
determinant `star (det g)`. A ring homomorphism `f : R → S` of commutative star rings that commutes
with `star` induces `GL_n(R) → GL_n(S)` (`Matrix.GeneralLinearGroup.map f`), and this map commutes
with the conjugate transpose.

## Main results

* `Matrix.GeneralLinearGroup.det_star`: `det (star g) = star (det g)`.
* `Matrix.GeneralLinearGroup.star_map`: `star (map f g) = map f (star g)`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The determinant of the conjugate transpose `star g` of an invertible matrix `g` is the
conjugate `star (det g)` of its determinant. -/
@[simp] theorem det_star (g : GL n R) :
    GeneralLinearGroup.det (star g) = star (GeneralLinearGroup.det g) :=
  Units.ext (by simp [Units.coe_star, star_eq_conjTranspose, det_conjTranspose])

variable {S : Type*} [CommRing S] [StarRing S]

/-- The base change of an invertible matrix along a ring homomorphism commuting with `star` commutes
with the conjugate transpose. -/
theorem star_map {f : R →+* S} (hf : ∀ a, f (star a) = star (f a)) (g : GL n R) :
    star (map f g) = map f (star g) :=
  Units.ext (conjTranspose_map f hf).symm

end Matrix.GeneralLinearGroup
