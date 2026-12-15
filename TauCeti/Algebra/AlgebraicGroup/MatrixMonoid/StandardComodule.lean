/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Representation
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction

/-!
# The standard representation of the matrix monoid

The generic matrix defines a coaction of the matrix-coordinate bialgebra `R[Xᵢⱼ]` on the column
space `ι → R`: the `j`-th standard basis vector goes to the `j`-th column of the generic matrix,
`eⱼ ↦ ∑ᵢ eᵢ ⊗ Xᵢⱼ`. This is the standard representation of the monoid scheme `Mat_ι`, the
tautological action of `End(V)` on `V` for `V = Rⁱ` with its standard basis. Under the canonical
identification `A ⊗[R] (ι → R) ≃ (ι → A)`, a matrix with entries in `A` acts by matrix-vector
multiplication (`TauCeti.MatrixMonoid.piScalarRight_comp_matrixRepresentation_standardComodule`).

This follows the standard comodule `TauCeti.GeneralLinear.standardComodule` of `GLₙ` and its
matrix action `TauCeti.GeneralLinear.piScalarRight_comp_endOfPoint`, with the coordinate
bialgebra in place of the Hopf algebra; the matrix action is read off from the general
computation `TauCeti.Comodule.piScalarRight_comp_endOfPoint` of point actions on column spaces.

## Main declarations

* `TauCeti.MatrixMonoid.standardComodule`: the standard comodule of the matrix monoid.
* `TauCeti.MatrixMonoid.coefficientMatrix_standardComodule`: its coefficient matrix in the
  standard basis is the generic matrix.
* `TauCeti.MatrixMonoid.piScalarRight_comp_matrixRepresentation_standardComodule`: a matrix acts
  on the standard representation by multiplication.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
-/

public section

open WithConv
open scoped Matrix TensorProduct

namespace TauCeti

namespace MatrixMonoid

universe u v

variable (R : Type u) [CommRing R] (ι : Type v) [Fintype ι] [DecidableEq ι]

private theorem counit_basisFun_genericMatrix (i j : ι) :
    Coalgebra.counit (R := R) (genericMatrix R ι i j) =
      (Pi.basisFun R ι).repr ((Pi.basisFun R ι) j) i :=
  Comodule.counit_basisFun_of_map_counit R (genericMatrix R ι)
    (map_counitAlgHom_genericMatrix R ι) i j

/-- The standard right comodule of the matrix-coordinate bialgebra on the column space: the
`j`-th basis vector goes to the `j`-th column of the generic matrix. -/
@[instance_reducible]
noncomputable def standardComodule : Comodule R (coordinateBialgebra R ι) (ι → R) :=
  Comodule.matrixComodule R (genericMatrix R ι) (map_comulAlgHom_genericMatrix R ι)
    (counit_basisFun_genericMatrix R ι)

/-- The standard coaction is the coaction attached to the generic matrix. -/
theorem standardComodule_coact :
    (standardComodule R ι).coact = Comodule.matrixCoact R (genericMatrix R ι) :=
  Comodule.matrixComodule_coact R (genericMatrix R ι) (map_comulAlgHom_genericMatrix R ι)
    (counit_basisFun_genericMatrix R ι)

/-- The standard coaction sends the `j`-th basis vector to the `j`-th column of the generic
matrix. -/
theorem standardComodule_coact_single (j : ι) :
    (standardComodule R ι).coact (Pi.single j 1) =
      ∑ i, (Pi.single i (1 : R) : ι → R) ⊗ₜ[R]
        coordinateBialgebraAlgEquiv R ι (MvPolynomial.X (i, j)) := by
  rw [standardComodule_coact]
  simp

/-- The coefficient matrix of the standard comodule in the standard basis is the generic
matrix. -/
theorem coefficientMatrix_standardComodule :
    letI := standardComodule R ι
    Comodule.coefficientMatrix (C := coordinateBialgebra R ι) (Pi.basisFun R ι) =
      genericMatrix R ι :=
  Comodule.coefficientMatrix_matrixComodule R (genericMatrix R ι)
    (map_comulAlgHom_genericMatrix R ι) (counit_basisFun_genericMatrix R ι)

variable {R ι} {A : Type*} [CommSemiring A] [Algebra R A]

/-- **Matrices act on the standard representation by multiplication.** Under the canonical
identification `A ⊗[R] (ι → R) ≃ (ι → A)`, a matrix `g` with entries in `A` acts on the standard
comodule as `v ↦ g *ᵥ v`. -/
theorem piScalarRight_comp_matrixRepresentation_standardComodule (g : Matrix ι ι A) :
    letI := standardComodule R ι
    (TensorProduct.piScalarRight R A A ι).toLinearMap ∘ₗ matrixRepresentation (ι → R) g =
      Matrix.mulVecLin g ∘ₗ (TensorProduct.piScalarRight R A A ι).toLinearMap := by
  let := standardComodule R ι
  rw [matrixRepresentation_apply, Comodule.piScalarRight_comp_endOfPoint,
    coefficientMatrix_standardComodule, map_genericMatrix_eq_pointToMatrix, toConv_ofConv,
    pointToMatrix_matrixToPoint]

end MatrixMonoid

end TauCeti
