/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# The group ring of an infinite cyclic group

The ring of Laurent polynomials `R[T;T⁻¹]` is Mathlib's `AddMonoidAlgebra R ℤ`, the group ring of
the integers written additively. So an isomorphism `e : G ≃* Multiplicative ℤ` identifies the group
ring `R[G]` with `R[T;T⁻¹]`, the element `g` going to `T ^ n` for `e g = ofAdd n`
(`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`). The fundamental group of the circle, through
its winding number, is the example that motivates it: modules over the group ring of `π₁(S¹)` are
modules over `R[T;T⁻¹]`. On the module over `R[T;T⁻¹]` of a representation `ρ` of `G`, `T ^ n`
acts as the group element `g` with `e g = ofAdd n` (`TauCeti.T_smul_eq_asModuleEquiv_symm_rho`).

## Main definitions

* `TauCeti.monoidAlgebraRingEquivLaurentPolynomial`: the group ring of an infinite cyclic group,
  with a chosen generator, is the ring of Laurent polynomials.
* `TauCeti.monoidAlgebraAlgEquivLaurentPolynomial`: the same identification as an isomorphism of
  `R`-algebras.

## Main results

* `TauCeti.T_smul_eq_asModuleEquiv_symm_rho`: `T ^ n` acts on a representation as the group
  element `g` with `e g = ofAdd n`.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti

section Semiring

variable (R : Type*) [Semiring R] {G : Type*} [Monoid G]

/-- **The group ring of an infinite cyclic group is the ring of Laurent polynomials**: an
isomorphism `e : G ≃* Multiplicative ℤ` identifies `R[G]` with `R[T;T⁻¹]`, the element `g` going
to `T ^ n` for `e g = ofAdd n`. -/
def monoidAlgebraRingEquivLaurentPolynomial (e : G ≃* Multiplicative ℤ) :
    MonoidAlgebra R G ≃+* R[T;T⁻¹] :=
  (MonoidAlgebra.mapDomainRingEquiv R e).trans <|
    (MonoidAlgebra.toAdditive R (Multiplicative ℤ)).trans
      (AddMonoidAlgebra.mapDomainRingEquiv R (AddEquiv.additiveMultiplicative ℤ))

/-- The monomial `r g` goes to `C r * T n` for `e g = ofAdd n`. -/
@[simp]
theorem monoidAlgebraRingEquivLaurentPolynomial_single (e : G ≃* Multiplicative ℤ) (g : G)
    (r : R) :
    monoidAlgebraRingEquivLaurentPolynomial R e (MonoidAlgebra.single g r) =
      C r * T (e g).toAdd := by
  simp [monoidAlgebraRingEquivLaurentPolynomial]

/-- `T ^ n` comes from the group element `g` with `e g = ofAdd n`. -/
@[simp]
theorem monoidAlgebraRingEquivLaurentPolynomial_symm_T (e : G ≃* Multiplicative ℤ) (n : ℤ) :
    (monoidAlgebraRingEquivLaurentPolynomial R e).symm (T n) =
      MonoidAlgebra.single (e.symm (.ofAdd n)) 1 := by
  rw [RingEquiv.symm_apply_eq]
  simp

end Semiring

section CommSemiring

variable (R : Type*) [CommSemiring R] {G : Type*} [Monoid G]

/-- **The group algebra of an infinite cyclic group is the algebra of Laurent polynomials**: the
`R`-algebra version of `TauCeti.monoidAlgebraRingEquivLaurentPolynomial`. -/
def monoidAlgebraAlgEquivLaurentPolynomial (e : G ≃* Multiplicative ℤ) :
    MonoidAlgebra R G ≃ₐ[R] R[T;T⁻¹] :=
  .ofCommutes (monoidAlgebraRingEquivLaurentPolynomial R e) fun r ↦ by simp

/-- The monomial `r g` goes to `C r * T n` for `e g = ofAdd n`. -/
@[simp]
theorem monoidAlgebraAlgEquivLaurentPolynomial_single (e : G ≃* Multiplicative ℤ) (g : G)
    (r : R) :
    monoidAlgebraAlgEquivLaurentPolynomial R e (MonoidAlgebra.single g r) =
      C r * T (e g).toAdd :=
  monoidAlgebraRingEquivLaurentPolynomial_single R e g r

/-- `T ^ n` comes from the group element `g` with `e g = ofAdd n`. -/
@[simp]
theorem monoidAlgebraAlgEquivLaurentPolynomial_symm_T (e : G ≃* Multiplicative ℤ) (n : ℤ) :
    (monoidAlgebraAlgEquivLaurentPolynomial R e).symm (T n) =
      MonoidAlgebra.single (e.symm (.ofAdd n)) 1 :=
  monoidAlgebraRingEquivLaurentPolynomial_symm_T R e n

end CommSemiring

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- **`T` acts as the chosen generator**: on the module over `R[T;T⁻¹]` of a representation `ρ` of
`G`, the restriction of scalars of its module over `R[G]` along
`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`, `T ^ n` acts as the group element `g` with
`e g = ofAdd n`. The carrier of this module is `ρ.asModule`, which `ρ.asModuleEquiv` identifies with
the space of `ρ`. -/
theorem T_smul_eq_asModuleEquiv_symm_rho (e : G ≃* Multiplicative ℤ) {V : Type*}
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (n : ℤ)
    (v : (ModuleCat.restrictScalars
      (monoidAlgebraRingEquivLaurentPolynomial R e).symm.toRingHom).obj
        (Rep.equivalenceModuleMonoidAlgebra.functor.obj (Rep.of ρ))) :
    (T n : R[T;T⁻¹]) • v = ρ.asModuleEquiv.symm (ρ (e.symm (.ofAdd n)) (ρ.asModuleEquiv v)) := by
  apply ρ.asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply, ModuleCat.restrictScalars.smul_def, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, monoidAlgebraRingEquivLaurentPolynomial_symm_T]
  -- `v` lies in `ρ.asModule`, the carrier of both modules, so `ρ.asModuleEquiv` applies to it.
  exact (ρ.asModuleEquiv_map_smul (MonoidAlgebra.single _ 1) v).trans (by simp)

end TauCeti
