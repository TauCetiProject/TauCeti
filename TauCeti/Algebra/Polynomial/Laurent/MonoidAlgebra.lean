/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# The group ring of an infinite cyclic group

The ring of Laurent polynomials `R[T;T⁻¹]` is Mathlib's `AddMonoidAlgebra R ℤ`, the group ring of
the integers written additively. So an isomorphism `e : G ≃* Multiplicative ℤ` identifies the group
ring `R[G]` with `R[T;T⁻¹]`, the element `g` going to `T ^ n` for `e g = ofAdd n`
(`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`). The fundamental group of the circle, through
its winding number, is the example that motivates it: modules over the group ring of `π₁(S¹)` are
modules over `R[T;T⁻¹]`.

## Main definitions

* `TauCeti.monoidAlgebraRingEquivLaurentPolynomial`: the group ring of an infinite cyclic group,
  with a chosen generator, is the ring of Laurent polynomials.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti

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
  rw [RingEquiv.symm_apply_eq, monoidAlgebraRingEquivLaurentPolynomial_single,
    MulEquiv.apply_symm_apply, toAdd_ofAdd, map_one, one_mul]

end TauCeti
