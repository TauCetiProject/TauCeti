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
determinant `star (det g)`.

## Main results

* `Matrix.GeneralLinearGroup.det_star`: `det (star g) = star (det g)`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The determinant of the conjugate transpose `star g` of an invertible matrix `g` is the
conjugate `star (det g)` of its determinant. -/
@[simp] theorem det_star (g : GL n R) :
    GeneralLinearGroup.det (star g) = star (GeneralLinearGroup.det g) :=
  Units.ext (by simp [Units.coe_star, star_eq_conjTranspose, det_conjTranspose])

end Matrix.GeneralLinearGroup
