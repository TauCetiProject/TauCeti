/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Matrix
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential

/-!
# The differentiated standard representation of `GLₙ`

A tangent vector `d` at the identity of `GLₙ` acts on the standard comodule `Rⁿ` by matrix
multiplication with `tangentMatrix n d`. Over any commutative base ring `R`, this identifies
`Lie(GLₙ)` with the endomorphism Lie algebra `End_R(Rⁿ)`.

## Main declarations

* `TauCeti.GeneralLinear.differential_standardComodule`: `Comodule.differential d` on `Rⁿ` is
  `Matrix.mulVecLin (tangentMatrix n d)`.
* `TauCeti.GeneralLinear.standardComoduleDifferentialEndLieEquiv`: Lie equivalence
  `Lie(GLₙ) ≃ₗ⁅R⁆ End_R(Rⁿ)` matching `Comodule.differential`
  (`TauCeti.GeneralLinear.standardComoduleDifferentialEndLieEquiv_apply`).
-/

public section

namespace TauCeti.GeneralLinear

universe u

section

variable {R : Type u} [CommRing R]

/-- The differentiated standard representation of `GLₙ` on `Rⁿ` acts by matrix multiplication
with the tangent matrix. -/
theorem differential_standardComodule (n : ℕ)
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R)) :
    (letI := standardComodule R n
     Comodule.differential (R := R) (H := coordinateHopfAlgebra R n) (M := Fin n → R) d) =
      Matrix.mulVecLin (tangentMatrix n d) := by
  let _ := standardComodule R n
  apply LinearMap.ext
  intro v
  rw [Comodule.differential_apply, LinearMap.tensorComponent_def, standardComodule_coact]
  have h := LinearMap.congr_fun
    (rid_lTensor_comp_standardCoact R n
      ((Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R n) R).toLinearMap ∘ₗ
        d.toLinearMap)) v
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe] at h
  rw [LinearMap.comp_apply, h, Matrix.mulVecLin_apply]
  congr 1
  ext i j
  simp only [tangentMatrix_apply, Matrix.of_apply]

end

section LieEquiv

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The tangent Lie algebra of `GLₙ` identified with `End_R(Rⁿ)` via the tangent matrix and
`Matrix.toLin'`. -/
noncomputable def standardComoduleDifferentialEndLieEquiv (R : Type u) [CommRing R] (n : ℕ) :
    Derivation R (coordinateHopfAlgebra R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R) ≃ₗ⁅R⁆
      Module.End R (Fin n → R) :=
  (tangentLieEquivMatrix (R := R) (B := R) n).trans lieEquivMatrix'.symm

/-- `standardComoduleDifferentialEndLieEquiv` acts by the differentiated standard
representation. -/
@[simp]
theorem standardComoduleDifferentialEndLieEquiv_apply (R : Type u) [CommRing R] (n : ℕ)
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R)) :
    standardComoduleDifferentialEndLieEquiv R n d =
      (letI := standardComodule R n
       Comodule.differential (R := R) (H := coordinateHopfAlgebra R n) (M := Fin n → R) d) := by
  simp only [standardComoduleDifferentialEndLieEquiv, LieEquiv.trans_apply,
    tangentLieEquivMatrix_apply, lieEquivMatrix'_symm_apply]
  rw [differential_standardComodule n d]
  ext _ _
  rfl

end LieEquiv

end TauCeti.GeneralLinear
