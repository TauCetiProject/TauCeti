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
  have hc : (Matrix.scalar (Fin n) c).mulVecLin = c • LinearMap.id :=
    LinearMap.ext fun v ↦ funext fun i ↦ by simp [Matrix.mulVec_diagonal]
  have h := piScalarRight_comp_endOfPoint R n g
  rw [Matrix.GeneralLinearGroup.coe_toLin, hg, hc] at h
  refine (LinearMap.cancel_left (LinearEquiv.injective
    (TensorProduct.piScalarRight R A A (Fin n)))).mp ?_
  simpa only [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, LinearMap.comp_id]
    using h

end TauCeti.GeneralLinear
