/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basis
public import TauCeti.RingTheory.MvPolynomial.Demazure.Pairing
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The nilHecke algebra as a matrix algebra over symmetric polynomials

Over every commutative ring `R`, the polynomial representation identifies the nilHecke algebra
`NHₙ` with the algebra of `Λ`-linear endomorphisms of `R[x₁, …, xₙ]`, where `Λ` is the
symmetric polynomials. Since the polynomial ring is free of rank `n!` over `Λ` on the Artin
monomials, `NHₙ` is a matrix algebra of size `n!` over `Λ`.

Injectivity is the faithfulness of the polynomial representation. For surjectivity, let `bₐ`
be the Artin monomials and `bᵃ` the basis dual to them for the perfect pairing
`(f, g) ↦ ∂_{w₀}(f g)`. Every polynomial is `g = ∑ₐ ∂_{w₀}(g bₐ) bᵃ`, so a `Λ`-linear `φ` is
`g ↦ ∑ₐ φ(bᵃ) ∂_{w₀}(bₐ g)`, the operator of the nilHecke element
`∑ₐ φ(bᵃ) ∂_{w₀} bₐ`, with the polynomials acting through the dots.

## Main results

* `TauCeti.NilHeckeAlgebra.polynomialRepresentation_surjective`: every `Λ`-linear endomorphism of
  the polynomial ring is the action of a nilHecke element.
* `TauCeti.NilHeckeAlgebra.polynomialRepresentationAlgEquiv`: `NHₙ ≃ End_Λ(R[x₁, …, xₙ])`.
* `TauCeti.NilHeckeAlgebra.matrixAlgEquiv`: `NHₙ` is the algebra of square matrices over `Λ`
  indexed by the `n!` Artin exponents.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (the nilHecke algebra as the endomorphism algebra of polynomials over symmetric
  polynomials).
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial Module

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Every endomorphism over symmetric polynomials is nilHecke.** The polynomial representation
is surjective onto the `Λ`-linear endomorphisms of the polynomial ring, over every commutative
ring. -/
theorem polynomialRepresentation_surjective :
    Function.Surjective (polynomialRepresentation R n) := by
  intro φ
  let B := (LinearMap.mul (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R)).compr₂
    (longestDemazure R n)
  let b := artinMonomialBasis R n
  refine ⟨∑ a, polynomialMap R n (φ (B.leftDualBasis b a)) * dPerm Fin.revPerm *
    polynomialMap R n (b a), LinearMap.ext fun g ↦ ?_⟩
  conv_rhs => rw [← B.sum_apply_smul_leftDualBasis b g, map_sum]
  simp only [map_smul]
  simp [B, Subalgebra.smul_def, mul_comm]

/-- The polynomial representation is bijective onto the `Λ`-linear endomorphisms. -/
theorem polynomialRepresentation_bijective :
    Function.Bijective (polynomialRepresentation R n) :=
  ⟨polynomialRepresentation_injective, polynomialRepresentation_surjective⟩

variable (R n)

/-- **The nilHecke algebra is the endomorphism algebra of polynomials over symmetric
polynomials**: the polynomial representation as an algebra isomorphism
`NHₙ ≃ End_Λ(R[x₁, …, xₙ])`. -/
def polynomialRepresentationAlgEquiv : NilHeckeAlgebra R n ≃ₐ[R]
    Module.End (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  AlgEquiv.ofBijective (polynomialRepresentation R n) polynomialRepresentation_bijective

/-- **The nilHecke algebra is a matrix algebra over symmetric polynomials**, of size the number
`n!` of Artin exponents (`TauCeti.card_artinExponent`): a nilHecke element is sent to the matrix
of its polynomial operator in the Artin monomial basis. -/
def matrixAlgEquiv : NilHeckeAlgebra R n ≃ₐ[R]
    Matrix (ArtinExponent n) (ArtinExponent n) (symmetricSubalgebra (Fin n) R) :=
  (polynomialRepresentationAlgEquiv R n).trans
    ((LinearMap.toMatrixAlgEquiv (artinMonomialBasis R n)).restrictScalars R)

variable {R n}

/-- The isomorphism `NHₙ ≃ End_Λ(R[x₁, …, xₙ])` is the polynomial representation. -/
@[simp]
theorem polynomialRepresentationAlgEquiv_apply (a : NilHeckeAlgebra R n) :
    polynomialRepresentationAlgEquiv R n a = polynomialRepresentation R n a :=
  (rfl)

/-- The matrix of a nilHecke element is the matrix of its polynomial operator in the Artin
monomial basis. -/
@[simp]
theorem matrixAlgEquiv_apply (a : NilHeckeAlgebra R n) :
    matrixAlgEquiv R n a =
      LinearMap.toMatrix (artinMonomialBasis R n) (artinMonomialBasis R n)
        (polynomialRepresentation R n a) :=
  (rfl)

end TauCeti.NilHeckeAlgebra
