/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule

/-!
# The determinant of the standard representation of `GLₙ`

The coefficient matrix of the standard representation of `GLₙ` has as determinant the group-like
element `TauCeti.GeneralLinear.determinantGroupLike`. For `n = 2` this is the hypothesis of
`TauCeti.FGComoduleCat.detLineCup` and `TauCeti.FGComoduleCat.detLineCap`.

## Main results

* `TauCeti.GeneralLinear.det_coefficientMatrix_basisFun`: the determinant of the coefficient matrix.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] standardComodule

/-- The determinant of the coefficient matrix of the standard representation of `GLₙ` is the
determinant group-like element. -/
theorem det_coefficientMatrix_basisFun :
    (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))).det =
      (determinantGroupLike R n : coordinateHopfAlgebra R n) := by
  rw [coefficientMatrix_basisFun, det_genericMatrix]

end TauCeti.GeneralLinear
