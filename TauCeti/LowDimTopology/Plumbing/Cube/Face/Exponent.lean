/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.Generator

/-!
# The lower-face exponent as a weight difference

The cubical generators for lattice homology have two codimension-one faces in each direction:
a lower face and an upper face. The `U`-exponents attached to these faces are differences between
the cube weight and the face weight. `Cube/Generator` states the lower-face exponent through the
cube with a direction erased; this file restates it through the lower face itself, matching the
statement of the upper-face exponent.

## Main results

* `TauCeti.PlumbingCube.characteristicLowerFaceExponent_natCast_lowerFace`: the lower-face
  exponent, cast to `ℤ`, is the cube weight minus the lower-face weight.

## References

The face-exponent convention follows Némethi, [arXiv:0709.0841](https://arxiv.org/abs/0709.0841).
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (P : PlumbingGraph V) (k : P.characteristicVectors)
variable (C : PlumbingCube V) {v : V}

/-- The lower-face exponent, cast back to `ℤ`, is the difference between the bundled cube weight
and the lower face weight. -/
theorem characteristicLowerFaceExponent_natCast_lowerFace
    (hv : v ∈ C.directions) :
    (characteristicLowerFaceExponent P k C v : ℤ) =
      characteristicWeight P k C - characteristicWeight P k (C.lowerFace v hv) := by
  rw [characteristicLowerFaceExponent_natCast]
  have hface : C.eraseDirection v = C.lowerFace v hv := by
    apply PlumbingCube.ext
    · simp
    · simp
  rw [hface]

end PlumbingCube

end TauCeti
