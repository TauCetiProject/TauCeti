/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule

/-!
# Scalar points of `GLₙ` on the standard representation

A point of `GLₙ` whose matrix is the scalar matrix `c` acts on the standard representation by `c`.

## Main results

* `TauCeti.GeneralLinear.endOfPoint_eq_smul_id`: this action, for points with values in any
  commutative algebra.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

attribute [local instance] standardComodule

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}

/-- A point of `GLₙ` whose matrix is the scalar matrix `c` acts on the standard comodule by `c`. -/
theorem endOfPoint_eq_smul_id {g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} {c : A}
    (hg : (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A) = Matrix.scalar (Fin n) c) :
    Comodule.endOfPoint (Fin n → R) g.ofConv = c • LinearMap.id := by
  let b := (Pi.basisFun R (Fin n)).baseChange A
  simpa only [b, Matrix.toLin_toMatrix, Matrix.toLin_scalar] using congrArg (Matrix.toLin b b)
    ((toMatrix_baseChange_basisFun_endOfPoint_standardComodule R n g).trans hg)

end TauCeti.GeneralLinear
