/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The determinant ratio of a pair of invertible matrices

For a ring homomorphism `red : R →+* S` to a commutative ring, the pair `(b, a) ∈ GL m R × GL n R`
has the determinant ratio `det b' / det a'`, where `b'` and `a'` denote the reductions of `b` and
`a` by `red`. The two matrices may have different sizes.

The character is part of the residue-matrix calculation of
`TauCeti.LinearAlgebra.Matrix.Residue.Fibre`. That calculation is behind
`New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), and is adapted from
TauCetiProject/TauCeti#50938 by sqrt-of-2.

## Main declarations

* `Matrix.detRatio red`: the character `(b, a) ↦ det b' / det a'` with values in `Sˣ`
  (`Matrix.detRatio_apply`).
-/

public section

namespace Matrix

variable {R S m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Semiring R] [CommRing S]

/-- The determinant ratio `det b' / det a'` of a pair, after reduction by `red`. -/
def detRatio (red : R →+* S) : GL m R × GL n R →* Sˣ :=
  (Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom)).comp (MonoidHom.fst _ _) /
    (Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom)).comp (MonoidHom.snd _ _)

/-- The value of the determinant ratio: the unit `det b'` divided by the unit `det a'`. -/
theorem detRatio_apply (red : R →+* S) (b : GL m R) (a : GL n R) :
    detRatio red (b, a) = Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom) b /
      Units.map (detMonoidHom.comp red.mapMatrix.toMonoidHom) a :=
  (rfl)

end Matrix
