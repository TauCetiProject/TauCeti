/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual

/-!
# Polynomials as a representation of `GLₙ` by substitution of standard vectors

A point of `GLₙ` with matrix `g` acts on polynomials in `n` variables by the substitution of
standard vectors `TauCeti.polynomialAction g`, sending `X j` to `∑ i, gᵢⱼ X i`. This file realizes
that action as a comodule over the coordinate Hopf algebra `O(GLₙ)`: the polynomial functions on
the dual of the standard representation, written in the coordinates of the dual basis. Its
coaction sends `X j` to `∑ i, X i ⊗ xᵢⱼ`, where `xᵢⱼ` are the entries of the generic matrix, and a
point acts by the substitution of its matrix over every commutative value algebra.

Restricted to the forms of degree `d`, this action is the representation `TauCeti.polynomialRep`.
Subspaces of forms, such as the forms of a fixed degree vanishing on a projective variety, thus
have stabilizers that are closed subgroups of `GLₙ`.

The polynomial functions on the standard representation itself
(`TauCeti.Comodule.polynomial` of the standard basis) carry the contragredient action instead,
`X i ↦ ∑ j, (g⁻¹)ᵢⱼ X j`, which is the substitution of standard vectors by the inverse transpose.

## Main declarations

* `TauCeti.GeneralLinear.polynomialActionComodule`: the comodule of polynomials on which a point
  of `GLₙ` acts by the substitution of standard vectors.
* `TauCeti.GeneralLinear.polynomialActionComodule_coact`: its coaction, the algebra homomorphism
  sending `X j` to `∑ i, X i ⊗ xᵢⱼ`.
* `TauCeti.GeneralLinear.algebraTensorAlgEquiv_endOfPoint_polynomialActionComodule`: an
  algebra-valued point acts by the substitution of its matrix.
* `TauCeti.GeneralLinear.basePointsRepresentation_polynomialActionComodule`: a rational point acts
  by the substitution of its matrix.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a.
-/

public section

open MvPolynomial WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] standardComodule

/-- The comodule of polynomials in `n` variables on which a point of `GLₙ` with matrix `g` acts by
the substitution of standard vectors `TauCeti.polynomialAction g`, sending `X j` to
`∑ i, gᵢⱼ X i` (`algebraTensorAlgEquiv_endOfPoint_polynomialActionComodule`). It is the comodule
of polynomial functions on the dual of the standard representation, in the coordinates of the
dual basis.

This is not a global instance, since `MvPolynomial (Fin n) R` carries many coactions. -/
@[implicit_reducible]
noncomputable def polynomialActionComodule :
    Comodule R (coordinateHopfAlgebra R n) (MvPolynomial (Fin n) R) :=
  letI := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  Comodule.polynomial (coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)).dualBasis

variable {R n}

/-- `polynomialActionComodule` is the polynomial comodule `TauCeti.Comodule.polynomial` of the
dual of the standard basis, for the dual of the standard comodule. -/
theorem polynomialActionComodule_def :
    polynomialActionComodule R n =
      letI := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
      Comodule.polynomial (coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)).dualBasis :=
  (rfl)

/-- The antipode of the matrix coefficients of the dual of the standard comodule, in the dual
basis, is the generic matrix: this is why the action is not contragredient. -/
private theorem antipode_matrixCoefficient_dualBasis (i j : Fin n) :
    letI := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
    HopfAlgebra.antipode R (Comodule.matrixCoefficient (C := coordinateHopfAlgebra R n)
        ((Pi.basisFun R (Fin n)).dualBasis.coord j) ((Pi.basisFun R (Fin n)).dualBasis i)) =
      genericMatrix R n i j := by
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  rw [← Comodule.coefficientMatrix_apply, Comodule.coefficientMatrix_dualBasis,
    Matrix.transpose_apply, Matrix.map_apply, HopfAlgebra.antipode_antipode,
    coefficientMatrix_basisFun]

/-- The coaction of `polynomialActionComodule` is the algebra homomorphism sending the variable
`X j` to `∑ i, X i ⊗ xᵢⱼ`, pairing the variables with the `j`-th column of the generic matrix. -/
theorem polynomialActionComodule_coact :
    letI := polynomialActionComodule R n
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) (M := MvPolynomial (Fin n) R) =
      (aeval fun j ↦ ∑ i, X i ⊗ₜ[R] genericMatrix R n i j).toLinearMap := by
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  rw [polynomialActionComodule_def, Comodule.polynomial_coact]
  congr 1
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [Comodule.polynomialCoact_X, aeval_X]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [antipode_matrixCoefficient_dualBasis]

/-- The coaction of `polynomialActionComodule` sends the variable `X j` to
`∑ i, X i ⊗ xᵢⱼ`, pairing the variables with the `j`-th column of the generic matrix. -/
theorem polynomialActionComodule_coact_X (j : Fin n) :
    letI := polynomialActionComodule R n
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) (X j : MvPolynomial (Fin n) R) =
      ∑ i, X i ⊗ₜ[R] genericMatrix R n i j := by
  rw [polynomialActionComodule_coact, AlgHom.toLinearMap_apply, aeval_X]

variable {A : Type*} [CommRing A] [Algebra R A]

/-- **Points act on polynomials by the substitution of standard vectors.** Under
`A ⊗[R] R[X] ≃ A[X]`, an `A`-point of `GLₙ` with matrix `g` acts on `1 ⊗ f` by
`TauCeti.polynomialAction g`, applied to `f` with its coefficients mapped to `A`. -/
theorem algebraTensorAlgEquiv_endOfPoint_polynomialActionComodule
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (f : MvPolynomial (Fin n) R) :
    letI := polynomialActionComodule R n
    MvPolynomial.algebraTensorAlgEquiv R A
        (Comodule.endOfPoint (MvPolynomial (Fin n) R) g.ofConv (1 ⊗ₜ f)) =
      polynomialAction (pointsMulEquiv n g : Matrix (Fin n) (Fin n) A)
        (MvPolynomial.map (algebraMap R A) f) := by
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  rw [polynomialActionComodule, Comodule.algebraTensorAlgEquiv_endOfPoint_polynomial,
    aeval_unique (polynomialAction (pointsMulEquiv n g : Matrix (Fin n) (Fin n) A)),
    aeval_map_algebraMap]
  refine congrArg (aeval · f) (funext fun j ↦ ?_)
  rw [Function.comp_apply, polynomialAction_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [antipode_matrixCoefficient_dualBasis, pointsMulEquiv_apply, pointToGeneralLinear_apply,
    genericMatrix_apply]

/-- **Rational points act on polynomials by the substitution of standard vectors.** -/
@[simp]
theorem basePointsRepresentation_polynomialActionComodule
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (f : MvPolynomial (Fin n) R) :
    letI := polynomialActionComodule R n
    Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R n)
        (MvPolynomial (Fin n) R) g f =
      polynomialAction (pointsMulEquiv n g : Matrix (Fin n) (Fin n) R) f := by
  let _ := polynomialActionComodule R n
  -- Over the base ring, `algebraTensorAlgEquiv` is the left unitor.
  have hlid (t : R ⊗[R] MvPolynomial (Fin n) R) :
      TensorProduct.lid R _ t = MvPolynomial.algebraTensorAlgEquiv R R t := by
    induction t with
    | tmul a p => simp [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.map_id]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [Comodule.basePointsRepresentation_apply, hlid,
    algebraTensorAlgEquiv_endOfPoint_polynomialActionComodule, Algebra.algebraMap_self,
    MvPolynomial.map_id]

end TauCeti.GeneralLinear
