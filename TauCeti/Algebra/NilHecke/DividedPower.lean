/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Idempotent
public import TauCeti.Algebra.NilHecke.Endomorphisms

/-!
# The regular nilHecke module as a sum of divided powers

Over every commutative ring, the left regular module of the nilHecke algebra on `n` strands
is a direct sum of `n!` copies of its polynomial module, and hence of its divided-power
left ideal `NHₙ eₙ`. The summands are indexed by the Artin exponents, whose number is `n!`.
Since this index type is finite, we express the direct sum as a function module.

The polynomial decomposition sends an operator to its values on the Artin monomial basis
over symmetric polynomials. It is linear for the left nilHecke action: left multiplication
of operators acts on each value. Composing each component with the inverse of evaluation
at the staircase monomial gives the divided-power decomposition. These are ungraded
isomorphisms; a graded decomposition additionally records the degrees of the Artin monomials
and the staircase evaluation.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the decomposition of the regular nilHecke module into polynomial modules.
* R. Rouquier, *2-Kac–Moody algebras*, §4.1.1, for divided powers.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (n : ℕ)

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
        polynomialRepresentationAlgEquiv_apply, smul_eq_polynomialRepresentation]
      rfl)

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
  exact congrFun ((regularModuleEquivPolynomial R n).apply_symm_apply f) i

/-- The left regular nilHecke module is a direct sum of `n!` copies of the divided-power
left ideal `NHₙ eₙ`. No field, characteristic, or nonzero-ring assumption is needed. -/
def regularModuleEquivDividedPower :
    NilHeckeAlgebra R n ≃ₗ[NilHeckeAlgebra R n]
      (ArtinExponent n → Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}) :=
  (regularModuleEquivPolynomial R n).trans
    (LinearEquiv.piCongrRight fun _ => (dividedPowerModuleEquiv R n).symm)

/-- Each divided-power component is obtained by lifting the action on an Artin monomial
through staircase evaluation. -/
@[simp]
theorem regularModuleEquivDividedPower_apply (a : NilHeckeAlgebra R n) (i : ArtinExponent n) :
    regularModuleEquivDividedPower R n a i =
      (dividedPowerModuleEquiv R n).symm (a • artinMonomialBasis R n i) := (rfl)

/-- The inverse divided-power decomposition reconstructs the polynomial operator by
evaluating each left-ideal component at the staircase monomial. -/
@[simp]
theorem polynomialRepresentation_regularModuleEquivDividedPower_symm
    (f : ArtinExponent n → Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}) :
    polynomialRepresentation R n ((regularModuleEquivDividedPower R n).symm f) =
      (artinMonomialBasis R n).constr (symmetricSubalgebra (Fin n) R)
        (fun i => dividedPowerModuleEquiv R n (f i)) := by
  apply (artinMonomialBasis R n).ext
  intro i
  rw [Module.Basis.constr_basis]
  have h := congrFun ((regularModuleEquivDividedPower R n).apply_symm_apply f) i
  have he := congrArg (dividedPowerModuleEquiv R n) h
  simpa only [regularModuleEquivDividedPower_apply, LinearEquiv.apply_symm_apply,
    smul_eq_polynomialRepresentation] using he

end TauCeti.NilHeckeAlgebra
