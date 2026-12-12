/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.StandardComodule

/-!
# Polynomial representations of `GLₙ` as actions of matrices

The polynomial coordinates `R[Xᵢⱼ]` include into the coordinate Hopf algebra `R[Xᵢⱼ, 1 / det]` of
`GLₙ` (`TauCeti.GeneralLinear.polynomialCoordinateBialgHom`); on points this is the inclusion of
invertible matrices among all matrices
(`TauCeti.GeneralLinear.pointToMatrix_comp_polynomialCoordinateBialgHom`). Consequently, when the
coaction of a rational `GLₙ`-module extends to the matrix monoid, a point of `GLₙ` acts through
the extended action of its invertible matrix
(`TauCeti.GeneralLinear.endOfPoint_eq_matrixRepresentation`): the polynomial representation is
the restriction to `GLₙ` of an action of all matrices, over every commutative value algebra.

The standard representation of `GLₙ` on `Rⁿ` is polynomial: it is the corestriction of the standard
representation of the matrix monoid (`TauCeti.GeneralLinear.corestrict_standardComodule`), and
this is its unique extension (`TauCeti.GeneralLinear.existsUnique_matrixMonoidComodule_standard`).
This holds over every commutative ring, including `n = 0`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
* J. S. Milne, *Algebraic Groups* (2017), §4.a.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The matrix of a point of `GLₙ`, viewed as a point of the matrix monoid through the polynomial
coordinates, is the invertible matrix that the point names. -/
@[simp]
theorem pointToMatrix_comp_polynomialCoordinateBialgHom {A : Type*} [CommRing A] [Algebra R A]
    (g : coordinateHopfAlgebra R n →ₐ[R] A) :
    MatrixMonoid.pointToMatrix (toConv (g.comp (polynomialCoordinateBialgHom R n).toAlgHom)) =
      (pointToGeneralLinear n (toConv g) : Matrix (Fin n) (Fin n) A) := by
  ext i j
  simp [pointToGeneralLinear_apply]

/-- **A polynomial representation is the restriction of an action of all matrices.** If the
coaction of a rational `GLₙ`-module `M` extends to the matrix monoid through `σ`, then a point of
`GLₙ` acts on `A ⊗[R] M` as its invertible matrix acts through the extended action. -/
theorem endOfPoint_eq_matrixRepresentation
    (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
    (σ : Comodule R (MatrixMonoid.coordinateBialgebra R (Fin n)) M)
    (hσ : (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor M ∘ₗ σ.coact =
      Comodule.coact (R := R) (C := coordinateHopfAlgebra R n))
    {A : Type*} [CommRing A] [Algebra R A] (g : coordinateHopfAlgebra R n →ₐ[R] A) :
    Comodule.endOfPoint M g =
      (letI := σ; MatrixMonoid.matrixRepresentation M
        (pointToGeneralLinear n (toConv g) : Matrix (Fin n) (Fin n) A)) := by
  let := σ
  rw [← endOfPoint_matrixMonoidComodule R n M σ hσ g,
    ← pointToMatrix_comp_polynomialCoordinateBialgHom,
    MatrixMonoid.matrixRepresentation_pointToMatrix, ofConv_toConv]

variable (R n)

/-- The standard matrix-monoid coaction, pushed into the coordinates of `GLₙ`, is the standard
coaction of `GLₙ`. -/
theorem lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact :
    (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor (Fin n → R) ∘ₗ
        (MatrixMonoid.standardComodule R (Fin n)).coact =
      (standardComodule R n).coact := by
  apply (Pi.basisFun R (Fin n)).ext
  intro j
  rw [standardComodule_coact, LinearMap.comp_apply, Pi.basisFun_apply,
    MatrixMonoid.standardComodule_coact_single, standardCoact_apply_basisFun]
  simp

/-- **The standard representation of `GLₙ` is polynomial**: it is the corestriction of the
standard representation of the matrix monoid along the inclusion of polynomial coordinates. -/
theorem corestrict_standardComodule :
    (letI := MatrixMonoid.standardComodule R (Fin n);
      Comodule.Corestrict (polynomialCoordinateBialgHom R n).toCoalgHom) =
      standardComodule R n := by
  let := standardComodule R n
  exact CoalgHom.corestrict_eq_of_factor _ (MatrixMonoid.standardComodule R (Fin n))
    (lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact R n)

/-- The standard coaction of `GLₙ` extends uniquely to the matrix monoid, and the extension is the
standard coaction of the matrix monoid. -/
theorem existsUnique_matrixMonoidComodule_standard :
    ∃! σ : Comodule R (MatrixMonoid.coordinateBialgebra R (Fin n)) (Fin n → R),
      (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor (Fin n → R) ∘ₗ
          σ.coact = (standardComodule R n).coact := by
  refine ⟨MatrixMonoid.standardComodule R (Fin n),
    lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact R n, fun σ hσ ↦ ?_⟩
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := Fin n → R)
    (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap
    (polynomialCoordinateBialgHom_injective R n)
  apply Comodule.ext
  refine LinearMap.ext fun m ↦ hinj ?_
  have h := LinearMap.congr_fun
    (hσ.trans (lTensor_polynomialCoordinateBialgHom_comp_standardComodule_coact R n).symm) m
  simpa only [LinearMap.comp_apply] using h

end TauCeti.GeneralLinear
