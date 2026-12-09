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

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R n) in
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
      (dividedPowerModuleEquiv R n).symm (a • artinMonomialBasis R n i) := by
  simp only [regularModuleEquivDividedPower, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, regularModuleEquivPolynomial_apply]

/-- The inverse divided-power decomposition reconstructs the polynomial operator by
evaluating each left-ideal component at the staircase monomial. -/
@[simp]
theorem polynomialRepresentation_regularModuleEquivDividedPower_symm
    (f : ArtinExponent n → Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}) :
    polynomialRepresentation R n ((regularModuleEquivDividedPower R n).symm f) =
      (artinMonomialBasis R n).constr (symmetricSubalgebra (Fin n) R)
        (fun i => dividedPowerModuleEquiv R n (f i)) := by
  have h : (LinearEquiv.piCongrRight
      (fun _ : ArtinExponent n => (dividedPowerModuleEquiv R n).symm)).symm f =
        (fun i => dividedPowerModuleEquiv R n (f i)) := by
    funext i
    simp only [LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
      LinearEquiv.symm_symm]
  rw [regularModuleEquivDividedPower, LinearEquiv.symm_trans_apply, h]
  exact polynomialRepresentation_regularModuleEquivPolynomial_symm _

end TauCeti.NilHeckeAlgebra
