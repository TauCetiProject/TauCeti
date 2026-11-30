/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.LinearAlgebra.Pi

/-!
# Factors of a product of rings

For a family of non-unital semirings `R i`, the function `Pi.single i : R i → Π j, R j`,
supported at `i`, is additive and multiplicative. This file packages it as a non-unital ring
homomorphism `NonUnitalRingHom.single R i`, the non-unital companion of Mathlib's
`MulHom.single` and `AddMonoidHom.single`. It is a right inverse of the evaluation
`Pi.evalNonUnitalRingHom R i`, whose coercion `Pi.coe_evalNonUnitalRingHom` puts in simp normal
form, and it is not unital as soon as another factor is nonzero. Applied entrywise, it shows that
a matrix over `R i` placed in the factor `i` keeps properties such as idempotence. It
describes the objects of a finite product of rings that are supported in a single factor, for
instance idempotent matrices.

For a ring equivalence `e : E ≃+* ∀ i, A i`, `RingEquiv.symm_single_one_mul` and
`RingEquiv.symm_single_mul` record multiplication identities for the coordinate slices
`e.symm (Pi.single i a)`.

A product `∀ i, A i` of rings is also isomorphic to the product of its nonzero factors, since a
zero factor contributes nothing. The isomorphism `RingEquiv.piNontrivial` splits the product along
the predicate `Nontrivial (A i)` (`RingEquiv.piEquivPiSubtypeProd`) and absorbs the product of the
zero factors, itself a zero ring (`RingEquiv.prodZeroRing`).

## Main definitions

* `NonUnitalRingHom.single R i : R i →ₙ+* Π j, R j`: the inclusion of the factor `i`.
* `RingEquiv.piNontrivial A : (∀ i, A i) ≃+* ∀ j : {i // Nontrivial (A i)}, A j`: restriction to
  the nonzero factors; its inverse fills the zero factors with `0`.
* `RingEquiv.sumPiEquivProdPi R : (∀ i, R i) ≃+* (∀ i, R (.inl i)) × (∀ i', R (.inr i'))`: a
  product indexed by a sum `ι ⊕ ι'` as a product of two products.
-/

public section

/-- The evaluation `Pi.evalNonUnitalRingHom R i` is the function `f ↦ f i`. -/
@[simp]
theorem Pi.coe_evalNonUnitalRingHom {ι : Type*} (R : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (R i)] (i : ι) :
    ⇑(Pi.evalNonUnitalRingHom R i) = fun f ↦ f i :=
  (rfl)

namespace NonUnitalRingHom

variable {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, NonUnitalNonAssocSemiring (R i)]

/-- **The inclusion of a factor** `R i →ₙ+* Π j, R j`, as the elements supported at `i`: this is
`Pi.single i` as a non-unital ring homomorphism. -/
def single (i : ι) : R i →ₙ+* ∀ j, R j :=
  { MulHom.single i, AddMonoidHom.single R i with }

/-- `NonUnitalRingHom.single R i` is `Pi.single i`. -/
@[simp]
theorem coe_single (i : ι) : ⇑(single R i) = Pi.single i :=
  (rfl)

end NonUnitalRingHom

namespace RingEquiv

section CoordinateSlices

variable {E : Type*} [Semiring E] {ι : Type*} [DecidableEq ι] {A : ι → Type*}
  [∀ i, Semiring (A i)]

/-- Multiplying on the left by `e.symm (Pi.single i 1)` projects `x` onto the `i`-th slice. -/
theorem symm_single_one_mul (e : E ≃+* ∀ i, A i) (i : ι) (x : E) :
    e.symm (Pi.single i 1) * x = e.symm (Pi.single i (e x i)) :=
  e.injective <| by simp [← Pi.single_mul_left]

/-- The `i`-th coordinate embedding `a ↦ e.symm (Pi.single i a)` preserves multiplication. -/
theorem symm_single_mul (e : E ≃+* ∀ i, A i) (i : ι) (u v : A i) :
    e.symm (Pi.single i (u * v)) = e.symm (Pi.single i u) * e.symm (Pi.single i v) := by
  rw [Pi.single_mul, map_mul]

end CoordinateSlices

section PiNontrivial

variable {ι : Type*} (A : ι → Type*) [∀ i, NonAssocSemiring (A i)]

open Classical in
/-- A product of rings is isomorphic to the product of its nonzero factors: restriction to the
indices `i` with `Nontrivial (A i)` is a ring isomorphism, whose inverse fills the remaining,
zero, factors with `0`. -/
noncomputable def piNontrivial : (∀ i, A i) ≃+* ∀ j : {i // Nontrivial (A i)}, A j :=
  haveI (i : {i // ¬Nontrivial (A i)}) : Subsingleton (A i) :=
    not_nontrivial_iff_subsingleton.mp i.property
  (piEquivPiSubtypeProd (fun i ↦ Nontrivial (A i)) A).trans
    (prodZeroRing (∀ j : {i // Nontrivial (A i)}, A j) (∀ j : {i // ¬Nontrivial (A i)}, A j)).symm

@[simp]
theorem piNontrivial_apply (x : ∀ i, A i) (j : {i // Nontrivial (A i)}) :
    piNontrivial A x j = x j :=
  (rfl)

open Classical in
theorem piNontrivial_symm_apply (y : ∀ j : {i // Nontrivial (A i)}, A j) (i : ι) :
    (piNontrivial A).symm y i = if h : Nontrivial (A i) then y ⟨i, h⟩ else 0 :=
  (rfl)

/-- On a nonzero factor, the inverse of `RingEquiv.piNontrivial` is the given coordinate. -/
@[simp]
theorem piNontrivial_symm_apply_coe (y : ∀ j : {i // Nontrivial (A i)}, A j)
    (j : {i // Nontrivial (A i)}) : (piNontrivial A).symm y j = y j := by
  classical
  rw [piNontrivial_symm_apply, dite_eq_left_of_eq_true (eq_true j.property)]

end PiNontrivial

/-- A product of rings indexed by a sum `ι ⊕ ι'` is the product of the subproducts indexed by `ι`
and by `ι'`. This is `Equiv.sumPiEquivProdPi` as a `RingEquiv`. -/
def sumPiEquivProdPi {ι ι' : Type*} (R : ι ⊕ ι' → Type*) [∀ i, NonUnitalNonAssocSemiring (R i)] :
    (∀ i, R i) ≃+* (∀ i, R (.inl i)) × (∀ i', R (.inr i')) where
  toEquiv := Equiv.sumPiEquivProdPi R
  map_mul' _ _ := (rfl)
  map_add' _ _ := (rfl)

@[simp]
theorem sumPiEquivProdPi_apply {ι ι' : Type*} (R : ι ⊕ ι' → Type*)
    [∀ i, NonUnitalNonAssocSemiring (R i)] (x : ∀ i, R i) :
    sumPiEquivProdPi R x = (fun i ↦ x (.inl i), fun i' ↦ x (.inr i')) :=
  (rfl)

@[simp]
theorem sumPiEquivProdPi_symm_apply {ι ι' : Type*} (R : ι ⊕ ι' → Type*)
    [∀ i, NonUnitalNonAssocSemiring (R i)] (y : (∀ i, R (.inl i)) × (∀ i', R (.inr i'))) :
    (sumPiEquivProdPi R).symm y = Sum.rec y.1 y.2 :=
  (rfl)

end RingEquiv

namespace LinearMap

/-- Precomposing a cyclic `R`-linear map on `∀ i, B i` with `LinearMap.single R B i` yields a
cyclic `R`-linear map on `B i`. -/
theorem comp_single_cyclic {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {B : ι → Type*} [∀ i, NonUnitalNonAssocSemiring (B i)] [∀ i, Module R (B i)]
    {M : Type*} [AddCommMonoid M] [Module R M] (t : (∀ i, B i) →ₗ[R] M)
    (hcyc : ∀ x y, t (x * y) = t (y * x)) (i : ι) (x y : B i) :
    (t.comp (LinearMap.single R B i)) (x * y) = (t.comp (LinearMap.single R B i)) (y * x) := by
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  rw [Pi.single_mul, Pi.single_mul, hcyc]

end LinearMap
