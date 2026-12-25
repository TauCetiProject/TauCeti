/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual

/-!
# The comodule of polynomials over `O(GLₙ)`

Polynomials in `n` variables form a comodule over the coordinate Hopf algebra `O(GLₙ)`, the
polynomial functions on the dual of the standard representation. Its coaction is the algebra
homomorphism `X j ↦ ∑ i, X i ⊗ xᵢⱼ`, where `xᵢⱼ` are the entries of the generic matrix, and a point
`g` of `GLₙ` with values in any commutative algebra acts by the substitution of standard vectors
`TauCeti.polynomialAction g`, `X j ↦ ∑ i, gᵢⱼ X i`. Polynomial functions on the standard
representation itself are acted on by the contragredient substitution instead; it is the dual whose
action matches `TauCeti.polynomialRep` and `Matrix.GeneralLinearGroup.polynomialProjHomeomorph`.

## Main declarations

* `TauCeti.GeneralLinear.polynomialActionComodule`: the comodule of polynomials over `O(GLₙ)`.
* `TauCeti.GeneralLinear.polynomialActionComodule_coact`: its coaction.
* `TauCeti.GeneralLinear.algebraTensorAlgEquiv_endOfPoint_polynomialActionComodule`: a point with
  values in a commutative algebra acts by the substitution of standard vectors.
* `TauCeti.GeneralLinear.basePointsRepresentation_polynomialActionComodule` and
  `TauCeti.GeneralLinear.matrixAction_polynomialActionComodule`: the same for base-valued points
  and invertible matrices.
-/

public section

open Module MvPolynomial TauCeti
open scoped TensorProduct

universe u

noncomputable section

namespace TauCeti.GeneralLinear

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The comodule of polynomials in `n` variables over the coordinate Hopf algebra of `GLₙ`: the
polynomial functions on the dual of the standard representation, in the coordinates of the dual
basis. An invertible matrix `g` acts by the substitution of standard vectors
`TauCeti.polynomialAction g`, which sends `X j` to `∑ i, gᵢⱼ X i`
(`TauCeti.GeneralLinear.matrixAction_polynomialActionComodule`).

This is deliberately not a global instance, since `MvPolynomial (Fin n) R` carries many
coactions. -/
@[implicit_reducible]
def polynomialActionComodule : Comodule R (coordinateHopfAlgebra R n) (MvPolynomial (Fin n) R) :=
  letI := standardComodule R n
  letI := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  Comodule.polynomial (coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)).dualBasis

variable {R n}

/-- The coefficients of the coaction on polynomials: the antipode of the matrix coefficients of
the dual of the standard representation, in the dual basis, are the entries of the generic
matrix. -/
private theorem antipode_matrixCoefficient_dualBasis (i j : Fin n) :
    letI := standardComodule R n
    letI := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
    HopfAlgebra.antipode R (Comodule.matrixCoefficient (C := coordinateHopfAlgebra R n)
        ((Pi.basisFun R (Fin n)).dualBasis.coord j) ((Pi.basisFun R (Fin n)).dualBasis i)) =
      genericMatrix R n i j := by
  let _ := standardComodule R n
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  have h := congrFun (congrFun (Comodule.coefficientMatrix_dualBasis
    (H := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))) j) i
  rw [Matrix.transpose_apply, Matrix.map_apply, Comodule.coefficientMatrix_apply,
    Comodule.coefficientMatrix_apply] at h
  rw [h, HopfAlgebra.antipode_antipode, genericMatrix_eq_matrixCoefficient]

/-- The coaction on polynomials is the algebra homomorphism sending the variable `X j` to
`∑ i, X i ⊗ xᵢⱼ`, where `xᵢⱼ` are the entries of the generic matrix. -/
theorem polynomialActionComodule_coact :
    letI := polynomialActionComodule R n
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) (M := MvPolynomial (Fin n) R) =
      AlgHom.toLinearMap (aeval fun j ↦ ∑ i, X i ⊗ₜ[R] genericMatrix R n i j :
        MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R ⊗[R] coordinateHopfAlgebra R n) := by
  let _ := standardComodule R n
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  refine (Comodule.polynomial_coact (H := coordinateHopfAlgebra R n)
    (Pi.basisFun R (Fin n)).dualBasis).trans (congrArg _ (algHom_ext fun j ↦ ?_))
  rw [Comodule.polynomialCoact_X, aeval_X]
  simp only [antipode_matrixCoefficient_dualBasis]

/-- The coaction on polynomials sends the variable `X j` to `∑ i, X i ⊗ xᵢⱼ`, where `xᵢⱼ` are the
entries of the generic matrix. -/
theorem polynomialActionComodule_coact_X (j : Fin n) :
    letI := polynomialActionComodule R n
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) (X j : MvPolynomial (Fin n) R) =
      ∑ i, X i ⊗ₜ[R] genericMatrix R n i j := by
  rw [polynomialActionComodule_coact, AlgHom.toLinearMap_apply, aeval_X]

/-- **Points act on polynomials by substituting standard vectors.** Under
`A ⊗[R] R[X] ≃ A[X]`, a point `g` of `GLₙ` with values in a commutative `R`-algebra `A` acts on
the comodule of polynomials by `TauCeti.polynomialAction` of its matrix. -/
theorem algebraTensorAlgEquiv_endOfPoint_polynomialActionComodule {A : Type*} [CommRing A]
    [Algebra R A] (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A))
    (f : MvPolynomial (Fin n) R) :
    letI := polynomialActionComodule R n
    algebraTensorAlgEquiv R A (Comodule.endOfPoint (MvPolynomial (Fin n) R) g.ofConv (1 ⊗ₜ f)) =
      polynomialAction (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A)
        (map (algebraMap R A) f) := by
  let _ := standardComodule R n
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  let _ := polynomialActionComodule R n
  rw [Comodule.algebraTensorAlgEquiv_endOfPoint_polynomial,
    aeval_unique (polynomialAction (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A)),
    aeval_map_algebraMap]
  refine congrArg (fun φ ↦ aeval φ f) (funext fun i ↦ ?_)
  rw [Function.comp_apply, polynomialAction_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [antipode_matrixCoefficient_dualBasis, ← WithConv.toConv_ofConv g,
    ← map_genericMatrix_eq_coe_pointToGeneralLinear, Matrix.map_apply, WithConv.toConv_ofConv]

/-- **Base-valued points act on polynomials by substituting standard vectors.** A base-valued
point `g` of `GLₙ` acts on the comodule of polynomials by `TauCeti.polynomialAction` of its
matrix. -/
@[simp]
theorem basePointsRepresentation_polynomialActionComodule
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (f : MvPolynomial (Fin n) R) :
    letI := polynomialActionComodule R n
    Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R n)
        (MvPolynomial (Fin n) R) g f =
      polynomialAction (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) R) f := by
  let _ := polynomialActionComodule R n
  -- Over the base ring, `algebraTensorAlgEquiv` is the left unitor.
  have hlid (x : R ⊗[R] MvPolynomial (Fin n) R) :
      TensorProduct.lid R _ x = algebraTensorAlgEquiv R R x := by
    induction x using TensorProduct.inductionOn with
    | tmul a p => simp [algebraTensorAlgEquiv_tmul, map_id]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [Comodule.basePointsRepresentation_apply, hlid,
    algebraTensorAlgEquiv_endOfPoint_polynomialActionComodule, Algebra.algebraMap_self, map_id]

/-- **Invertible matrices act on polynomials by substituting standard vectors.** In the comodule
of polynomials over `O(GLₙ)`, an invertible matrix `g` acts by `TauCeti.polynomialAction g`. -/
@[simp]
theorem matrixAction_polynomialActionComodule (g : Matrix.GeneralLinearGroup (Fin n) R) :
    letI := polynomialActionComodule R n
    matrixAction (MvPolynomial (Fin n) R) g =
      (polynomialAction (g : Matrix (Fin n) (Fin n) R)).toLinearMap := by
  let _ := polynomialActionComodule R n
  refine LinearMap.ext fun f ↦ ?_
  rw [matrixAction_apply, basePointsRepresentation_polynomialActionComodule,
    pointToGeneralLinear_generalLinearToPoint, AlgHom.toLinearMap_apply]

end TauCeti.GeneralLinear
