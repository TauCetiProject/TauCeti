/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule

/-!
# Points with scalar matrix on the standard representation of `GLₙ`

Let `R` be a commutative ring and `A` a commutative `R`-algebra. An `A`-point of `GLₙ` whose matrix
is the scalar matrix `c` acts on the standard representation `Rⁿ`, after extension of scalars to
`A`, as multiplication by `c`.

## Main results

* `TauCeti.GeneralLinear.endOfPoint_eq_smul_id`: the action of such a point.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} {A : Type w} [CommRing A] [Algebra R A]

attribute [local instance] standardComodule

/-- A point of `GLₙ` whose matrix is the scalar matrix `c` acts on the standard comodule by `c`. -/
theorem endOfPoint_eq_smul_id {g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} {c : A}
    (hg : (pointsMulEquiv (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) =
      Matrix.scalar (Fin n) c) :
    Comodule.endOfPoint (Fin n → R) g.ofConv = c • LinearMap.id := by
  have hc : (Matrix.scalar (Fin n) c).mulVecLin = c • LinearMap.id :=
    LinearMap.ext fun v ↦ funext fun i ↦ by simp [Matrix.mulVec_diagonal]
  have h := piScalarRight_comp_endOfPoint R n g
  rw [Matrix.GeneralLinearGroup.coe_toLin, ← pointsMulEquiv_apply, hg, hc] at h
  refine (LinearMap.cancel_left (LinearEquiv.injective
    (TensorProduct.piScalarRight R A A (Fin n)))).mp ?_
  simpa only [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, LinearMap.comp_id]
    using h

end TauCeti.GeneralLinear
