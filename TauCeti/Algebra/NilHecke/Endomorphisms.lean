/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basis
public import TauCeti.Algebra.NilHecke.Scalars
public import TauCeti.RingTheory.MvPolynomial.Demazure.Pairing
public import Mathlib.Algebra.Central.End
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The nilHecke algebra as a matrix algebra over symmetric polynomials

Over every commutative ring `R`, the polynomial representation identifies the nilHecke algebra
`NHₙ` with the algebra of `Λ`-linear endomorphisms of `R[x₁, …, xₙ]`, where `Λ` is the
symmetric polynomials. Since the polynomial ring is free of rank `n!` over `Λ` on the Artin
monomials, `NHₙ` is a matrix algebra of size `n!` over `Λ`. Both identifications are
`Λ`-linear, with `Λ` acting on `NHₙ` through the dots. Consequently `NHₙ` is free of rank
`(n!)²` over `Λ`, and its centre is exactly `Λ`: the centre of the endomorphism algebra of a
free module over a commutative ring consists of the scalars.

Injectivity is the faithfulness of the polynomial representation. For surjectivity, let `bₐ`
be the Artin monomials and `bᵃ` the basis dual to them for the perfect pairing
`(f, g) ↦ ∂_{w₀}(f g)`. Every polynomial is `g = ∑ₐ ∂_{w₀}(g bₐ) bᵃ`, so a `Λ`-linear `φ` is
`g ↦ ∑ₐ φ(bᵃ) ∂_{w₀}(bₐ g)`, the operator of the nilHecke element
`∑ₐ φ(bᵃ) ∂_{w₀} bₐ`, with the polynomials acting through the dots.

## Main results

* `TauCeti.NilHeckeAlgebra.polynomialRepresentation_surjective`: every `Λ`-linear endomorphism of
  the polynomial ring is the action of a nilHecke element.
* `TauCeti.NilHeckeAlgebra.polynomialRepresentationAlgEquiv`: `NHₙ ≃ End_Λ(R[x₁, …, xₙ])`.
* `TauCeti.NilHeckeAlgebra.regularModuleEquivPolynomial`: the left regular module is a sum
  of `n!` polynomial modules, by evaluation on the Artin basis.
* `TauCeti.NilHeckeAlgebra.matrixAlgEquiv`: `NHₙ` is the algebra of square matrices over `Λ`
  indexed by the `n!` Artin exponents.
* `TauCeti.NilHeckeAlgebra.instIsCentralSymmetricSubalgebra`: the centre of `NHₙ` is `Λ`, as an
  `Algebra.IsCentral` instance.
* `TauCeti.NilHeckeAlgebra.center_eq_map_symmetricSubalgebra`: the central elements of `NHₙ`
  are exactly the symmetric polynomials in the dots.
* `TauCeti.NilHeckeAlgebra.finrank_symmetricSubalgebra`: over a nonzero ring, `NHₙ` is free
  of rank `(n!)²` over `Λ`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (the nilHecke algebra as the endomorphism algebra of polynomials over symmetric
  polynomials, and its centre).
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
polynomials**: the polynomial representation as an isomorphism of `Λ`-algebras
`NHₙ ≃ End_Λ(R[x₁, …, xₙ])`, with `Λ` acting on `NHₙ` through the dots. -/
def polynomialRepresentationAlgEquiv : NilHeckeAlgebra R n ≃ₐ[symmetricSubalgebra (Fin n) R]
    Module.End (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  AlgEquiv.ofBijective
    { (polynomialRepresentation R n).toRingHom with
      commutes' := polynomialRepresentation_algebraMap R n }
    polynomialRepresentation_bijective

/-- **The nilHecke algebra is a matrix algebra over symmetric polynomials**, of size the number
`n!` of Artin exponents (`TauCeti.card_artinExponent`): a nilHecke element is sent to the matrix
of its polynomial operator in the Artin monomial basis. -/
def matrixAlgEquiv : NilHeckeAlgebra R n ≃ₐ[symmetricSubalgebra (Fin n) R]
    Matrix (ArtinExponent n) (ArtinExponent n) (symmetricSubalgebra (Fin n) R) :=
  (polynomialRepresentationAlgEquiv R n).trans (LinearMap.toMatrixAlgEquiv (artinMonomialBasis R n))

variable {R n}

/-- The isomorphism `NHₙ ≃ End_Λ(R[x₁, …, xₙ])` is the polynomial representation. -/
@[simp]
theorem polynomialRepresentationAlgEquiv_apply (a : NilHeckeAlgebra R n) :
    polynomialRepresentationAlgEquiv R n a = polynomialRepresentation R n a :=
  (rfl)

variable (R n)

/-- The left regular nilHecke module is the sum of `n!` polynomial modules. The component
indexed by an Artin exponent is evaluation of the polynomial operator at that basis monomial. -/
def regularModuleEquivPolynomial :
    NilHeckeAlgebra R n ≃ₗ[NilHeckeAlgebra R n]
      (ArtinExponent n → MvPolynomial (Fin n) R) :=
  LinearEquiv.ofBijective
    { toFun a i := a • artinMonomialBasis R n i
      map_add' a b := by funext i; exact add_smul a b _
      map_smul' a b := by funext i; exact mul_smul a b _ }
    (by
      convert (((artinMonomialBasis R n).constr (symmetricSubalgebra (Fin n) R)).symm.bijective.comp
        (polynomialRepresentationAlgEquiv R n).bijective) using 1
      funext a i
      simp only [Function.comp_apply, Module.Basis.constr_symm_apply,
        polynomialRepresentationAlgEquiv_apply, LinearMap.coe_mk, AddHom.coe_mk,
        smul_eq_polynomialRepresentation])

/-- The polynomial component is the action on the corresponding Artin monomial. -/
@[simp]
theorem regularModuleEquivPolynomial_apply (a : NilHeckeAlgebra R n) (i : ArtinExponent n) :
    regularModuleEquivPolynomial R n a i = a • artinMonomialBasis R n i := (rfl)

/-- The inverse polynomial decomposition reconstructs the operator from its values on the
Artin basis over symmetric polynomials. -/
@[simp]
theorem polynomialRepresentation_regularModuleEquivPolynomial_symm
    (f : ArtinExponent n → MvPolynomial (Fin n) R) :
    polynomialRepresentation R n ((regularModuleEquivPolynomial R n).symm f) =
      (artinMonomialBasis R n).constr (symmetricSubalgebra (Fin n) R) f := by
  apply (artinMonomialBasis R n).ext
  intro i
  rw [Module.Basis.constr_basis]
  simpa only [regularModuleEquivPolynomial_apply, smul_eq_polynomialRepresentation] using
    congrFun ((regularModuleEquivPolynomial R n).apply_symm_apply f) i

variable {R n}

/-- The matrix of a nilHecke element is the matrix of its polynomial operator in the Artin
monomial basis. -/
@[simp]
theorem matrixAlgEquiv_apply (a : NilHeckeAlgebra R n) :
    matrixAlgEquiv R n a =
      LinearMap.toMatrix (artinMonomialBasis R n) (artinMonomialBasis R n)
        (polynomialRepresentation R n a) :=
  (rfl)

variable (R n)

/-- **The centre of the nilHecke algebra is the symmetric polynomials**: `NHₙ` is a central
algebra over `Λ`, over every commutative ring. -/
instance instIsCentralSymmetricSubalgebra :
    Algebra.IsCentral (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) :=
  .of_algEquiv _ _ _ (polynomialRepresentationAlgEquiv R n).symm

/-- The nilHecke algebra is a free module over symmetric polynomials. -/
instance : Module.Free (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) :=
  .of_equiv (polynomialRepresentationAlgEquiv R n).toLinearEquiv.symm

/-- The nilHecke algebra is a finite module over symmetric polynomials. -/
instance : Module.Finite (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) :=
  .equiv (polynomialRepresentationAlgEquiv R n).toLinearEquiv.symm

/-- The central elements of the nilHecke algebra are exactly the symmetric polynomials in the
dots. -/
theorem center_eq_map_symmetricSubalgebra :
    Subalgebra.center R (NilHeckeAlgebra R n) =
      (symmetricSubalgebra (Fin n) R).map (polynomialMap R n) := by
  ext a
  refine ⟨fun ha ↦ ?_, ?_⟩
  · have ha' : a ∈ Subalgebra.center (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) :=
      Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp ha)
    rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, p.property, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact polynomialMap_mem_center hp

/-- **The rank of the nilHecke algebra over symmetric polynomials** is `(n!)²`, over every
nonzero commutative ring. -/
@[simp]
theorem finrank_symmetricSubalgebra [Nontrivial R] :
    Module.finrank (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) = n.factorial ^ 2 := by
  rw [(polynomialRepresentationAlgEquiv R n).toLinearEquiv.finrank_eq, Module.finrank_linearMap,
    finrank_symmetricSubalgebra_mvPolynomial, Nat.card_fin, sq]

end TauCeti.NilHeckeAlgebra
