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
# Laurent polynomials and group rings

The ring of Laurent polynomials `R[T;T⁻¹]` is Mathlib's `AddMonoidAlgebra R ℤ`, the group ring of
the integers written additively. So an isomorphism `e : G ≃* Multiplicative ℤ` identifies the group
ring `R[G]` with `R[T;T⁻¹]`, the element `g` going to `T ^ n` for `e g = ofAdd n`
(`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`). The fundamental group of the circle, through
its winding number, is the example that motivates it: modules over the group ring of `π₁(S¹)` are
modules over `R[T;T⁻¹]`. On the module over `R[T;T⁻¹]` of a representation `ρ` of `G`, `T ^ n`
acts as the group element `g` with `e g = ofAdd n` (`TauCeti.T_smul_eq_asModuleEquiv_symm_rho`).

Adjoining an infinite cyclic factor to a group amounts to adjoining a Laurent variable:
`R[G][T;T⁻¹] ≅ R[G × ℤ]`. This allows induction on the rank of a free abelian group.

## Main definitions

* `TauCeti.laurentPolynomialRingEquivMonoidAlgebraProd`: Laurent polynomials
  over `R[G]` identify with `R[G × ℤ]`.

* `TauCeti.monoidAlgebraRingEquivLaurentPolynomial`: the group ring of an infinite cyclic group,
  with a chosen generator, is the ring of Laurent polynomials.
* `TauCeti.monoidAlgebraAlgEquivLaurentPolynomial`: the same identification as an isomorphism of
  `R`-algebras, for coefficients in an `R`-algebra that need not be commutative.

## Main results

* `TauCeti.coeff_monoidAlgebraRingEquivLaurentPolynomial`,
  `TauCeti.coeff_monoidAlgebraAlgEquivLaurentPolynomial`: the coefficient of `T ^ n` is the
  coefficient of the group element `g` with `e g = ofAdd n`.
* `TauCeti.T_smul_eq_asModuleEquiv_symm_rho`: `T ^ n` acts on a representation as the group
  element `g` with `e g = ofAdd n`.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti

section Product

variable (R G : Type*) [Semiring R] [Monoid G]

/-- Laurent polynomials with coefficients in `R[G]` form the monoid algebra of `G × ℤ`. -/
def laurentPolynomialRingEquivMonoidAlgebraProd :
    LaurentPolynomial (MonoidAlgebra R G) ≃+* MonoidAlgebra R (G × Multiplicative ℤ) :=
  (AddMonoidAlgebra.toMultiplicative (MonoidAlgebra R G) ℤ).trans <|
    MonoidAlgebra.curryRingEquiv.symm.trans <|
      MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.prodComm (M := Multiplicative ℤ) (N := G))

/-- The monomial `(k g) T ^ m` goes to `k (g, ofAdd m)`. -/
theorem laurentPolynomialRingEquivMonoidAlgebraProd_single (m : ℤ) (g : G) (k : R) :
    laurentPolynomialRingEquivMonoidAlgebraProd R G
      (AddMonoidAlgebra.single m (MonoidAlgebra.single g k)) =
      MonoidAlgebra.single (g, Multiplicative.ofAdd m) k := by
  rw [laurentPolynomialRingEquivMonoidAlgebraProd, RingEquiv.trans_apply, RingEquiv.trans_apply,
    AddMonoidAlgebra.toMultiplicative_single, MonoidAlgebra.curryRingEquiv_symm_single,
    MonoidAlgebra.mapDomainRingEquiv_single, MulEquiv.coe_prodComm, Prod.swap_prod_mk]

/-- Constant polynomials correspond to the inclusion of the first factor. -/
@[simp]
theorem laurentPolynomialRingEquivMonoidAlgebraProd_C (a : MonoidAlgebra R G) :
    laurentPolynomialRingEquivMonoidAlgebraProd R G (LaurentPolynomial.C a) =
      MonoidAlgebra.mapDomainRingHom R (MonoidHom.inl G (Multiplicative ℤ)) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single g k =>
    rw [← LaurentPolynomial.single_eq_C, laurentPolynomialRingEquivMonoidAlgebraProd_single,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, MonoidHom.inl_apply,
      ofAdd_zero]

/-- The constant embedding followed by the product identification, as a ring homomorphism. -/
theorem laurentPolynomialRingEquivMonoidAlgebraProd_comp_C :
    (laurentPolynomialRingEquivMonoidAlgebraProd R G).toRingHom.comp LaurentPolynomial.C =
      MonoidAlgebra.mapDomainRingHom R (MonoidHom.inl G (Multiplicative ℤ)) :=
  RingHom.ext (laurentPolynomialRingEquivMonoidAlgebraProd_C R G)

/-- The power `T ^ m` goes to the group element `(1, ofAdd m)`. -/
@[simp]
theorem laurentPolynomialRingEquivMonoidAlgebraProd_T (m : ℤ) :
    laurentPolynomialRingEquivMonoidAlgebraProd R G (T m) =
      MonoidAlgebra.single (1, Multiplicative.ofAdd m) 1 := by
  rw [T, MonoidAlgebra.one_def, laurentPolynomialRingEquivMonoidAlgebraProd_single]

/-- The inverse takes a group-ring basis term to a Laurent monomial. -/
@[simp] theorem laurentPolynomialRingEquivMonoidAlgebraProd_symm_single
    (g : G) (m : ℤ) (k : R) :
    (laurentPolynomialRingEquivMonoidAlgebraProd R G).symm
      (MonoidAlgebra.single (g, Multiplicative.ofAdd m) k) =
        LaurentPolynomial.C (MonoidAlgebra.single g k) * T m := by
  rw [RingEquiv.symm_apply_eq, ← single_eq_C_mul_T,
        laurentPolynomialRingEquivMonoidAlgebraProd_single]

/-- The coefficient at `(g, ofAdd m)` is the `g`-coefficient of the `m`-th Laurent coefficient. -/
@[simp] theorem coeff_laurentPolynomialRingEquivMonoidAlgebraProd
    (f : LaurentPolynomial (MonoidAlgebra R G)) (g : G) (m : ℤ) :
    (laurentPolynomialRingEquivMonoidAlgebraProd R G f).coeff (g, Multiplicative.ofAdd m) =
      (f.coeff m).coeff g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [AddMonoidAlgebra.single_add, map_add]
      simp only [MonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, hx, hy]
    | single h k =>
      rw [laurentPolynomialRingEquivMonoidAlgebraProd_single, AddMonoidAlgebra.coeff_single]
      by_cases hnm : n = m
      · subst n
        simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      · simp [MonoidAlgebra.coeff_single, hnm]

end Product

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

/-- The coefficient of `T ^ n` is the coefficient of the group element `g` with `e g = ofAdd n`. -/
@[simp]
theorem coeff_monoidAlgebraRingEquivLaurentPolynomial (e : G ≃* Multiplicative ℤ)
    (f : MonoidAlgebra R G) (n : ℤ) :
    (monoidAlgebraRingEquivLaurentPolynomial R e f).coeff n = f.coeff (e.symm (.ofAdd n)) := by
  simp [monoidAlgebraRingEquivLaurentPolynomial]

end Semiring

section Algebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] {G : Type*} [Monoid G]

/-- **The group algebra of an infinite cyclic group is the algebra of Laurent polynomials**: the
version of `TauCeti.monoidAlgebraRingEquivLaurentPolynomial` for the coefficients `A` of an
`R`-algebra, as an isomorphism of `R`-algebras. -/
def monoidAlgebraAlgEquivLaurentPolynomial (e : G ≃* Multiplicative ℤ) :
    MonoidAlgebra A G ≃ₐ[R] A[T;T⁻¹] :=
  .ofCommutes (monoidAlgebraRingEquivLaurentPolynomial A e) fun r ↦ by simp

/-- The monomial `a g` goes to `C a * T n` for `e g = ofAdd n`. -/
@[simp]
theorem monoidAlgebraAlgEquivLaurentPolynomial_single (e : G ≃* Multiplicative ℤ) (g : G)
    (a : A) :
    monoidAlgebraAlgEquivLaurentPolynomial R A e (MonoidAlgebra.single g a) =
      C a * T (e g).toAdd :=
  monoidAlgebraRingEquivLaurentPolynomial_single A e g a

/-- `T ^ n` comes from the group element `g` with `e g = ofAdd n`. -/
@[simp]
theorem monoidAlgebraAlgEquivLaurentPolynomial_symm_T (e : G ≃* Multiplicative ℤ) (n : ℤ) :
    (monoidAlgebraAlgEquivLaurentPolynomial R A e).symm (T n) =
      MonoidAlgebra.single (e.symm (.ofAdd n)) 1 :=
  monoidAlgebraRingEquivLaurentPolynomial_symm_T A e n

/-- The coefficient of `T ^ n` is the coefficient of the group element `g` with `e g = ofAdd n`. -/
@[simp]
theorem coeff_monoidAlgebraAlgEquivLaurentPolynomial (e : G ≃* Multiplicative ℤ)
    (f : MonoidAlgebra A G) (n : ℤ) :
    (monoidAlgebraAlgEquivLaurentPolynomial R A e f).coeff n = f.coeff (e.symm (.ofAdd n)) :=
  coeff_monoidAlgebraRingEquivLaurentPolynomial A e f n

end Algebra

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
