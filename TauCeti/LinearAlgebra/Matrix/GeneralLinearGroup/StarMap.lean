/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Base change of invertible matrices and the conjugate transpose

A ring homomorphism `f : R → S` of commutative star rings that commutes with `star` induces
`GL_n(R) → GL_n(S)` (`Matrix.GeneralLinearGroup.map f`), and this map commutes with the conjugate
transpose `star`.

## Main results

* `Matrix.GeneralLinearGroup.star_map`: `star (map f g) = map f (star g)`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] [CommRing S]
  [StarRing S]

/-- The base change of an invertible matrix along a ring homomorphism commuting with `star` commutes
with the conjugate transpose. -/
theorem star_map {f : R →+* S} (hf : ∀ a, f (star a) = star (f a)) (g : GL n R) :
    star (map f g) = map f (star g) :=
  Units.ext (conjTranspose_map f hf).symm

end Matrix.GeneralLinearGroup
