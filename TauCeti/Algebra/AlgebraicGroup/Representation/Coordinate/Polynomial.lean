/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial

/-!
# Polynomials in the matrix entries of a representation

Let `G` be an affine group with commutative coordinate ring `H` over a commutative ring `R`, and let
`V` be a representation of `G` with a finite basis `e`. The value of a polynomial at the coefficient
matrix of `e` is the image under `O(GLₙ) → H` of the corresponding polynomial function on `GLₙ`. If
`O(GLₙ) → H` is surjective, that is, if `G → GLₙ` is a closed immersion, every function on `G` is a
quotient of two such values, since `O(GLₙ)` is the localization of the polynomial ring at the
determinant.

## Main results

* `Module.Basis.aeval_coefficientMatrix`: evaluation at the coefficient matrix factors through
  `O(GLₙ) → H`.
* `Module.Basis.exists_isUnit_mul_aeval_coefficientMatrix_eq`: if `O(GLₙ) → H` is surjective, every
  function on `G` is a quotient of two polynomials in the matrix entries.

## References

* J. S. Milne, *Algebraic Groups* (2017), Remark 4.1.
-/

public section

open TauCeti TauCeti.Comodule

namespace Module.Basis

variable {R H V : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommMonoid V]
  [Module R V] [Comodule R H V] {n : ℕ} (e : Basis (Fin n) R V)

/-- The value of a polynomial at the coefficient matrix of a basis is the image of the polynomial
function on `GLₙ` under the coordinate morphism `O(GLₙ) → H`. -/
theorem aeval_coefficientMatrix (F : MvPolynomial (Fin n × Fin n) R) :
    MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) F =
      coordinateBialgHom (H := H) e (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n
        (GeneralLinear.coordinateRingMap R n F)) := by
  simpa only [Matrix.map_apply, GeneralLinear.genericMatrix_apply, BialgHom.coe_toAlgHom,
    coordinateBialgHom_X] using
      GeneralLinear.aeval_map_genericMatrix R n (coordinateBialgHom (H := H) e).toAlgHom F

/-- **Functions on a closed subgroup of `GLₙ`.** If `O(GLₙ) → H` is surjective, every `x : H` is a
quotient of two polynomials in the entries of the coefficient matrix, whose denominator is a
unit. -/
theorem exists_isUnit_mul_aeval_coefficientMatrix_eq
    (he : Function.Surjective (coordinateBialgHom (H := H) e)) (x : H) :
    ∃ F D : MvPolynomial (Fin n × Fin n) R,
      IsUnit (MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) D) ∧
        x * MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) D =
          MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) F := by
  obtain ⟨z, rfl⟩ := he x
  obtain ⟨m, F, hF⟩ := GeneralLinear.exists_mul_det_genericMatrix_pow_eq R n z
  refine ⟨F, (Matrix.mvPolynomialX (Fin n) (Fin n) R).det ^ m, ?_, ?_⟩ <;>
    simp only [aeval_coefficientMatrix, map_pow, GeneralLinear.coordinateRingMap_det_mvPolynomialX]
  · exact ((GeneralLinear.isUnit_det_genericMatrix R n).map (coordinateBialgHom (H := H) e)).pow m
  · rw [← hF, map_mul, map_pow]

end Module.Basis
