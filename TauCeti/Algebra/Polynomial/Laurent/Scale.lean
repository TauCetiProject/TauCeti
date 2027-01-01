/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# The scaling substitution `X ↦ X T`

The multiplicative group acts on the affine line by scaling. On coordinate rings over `A` this is
the substitution `A[X] → A[X][T;T⁻¹]`, `X ↦ X T`. It is the restriction to polynomials of the
comultiplication `LaurentPolynomial.comulRingHom` of the multiplicative group. It records the
grading of `A[X]` by degree: the coefficient of `Tⁿ` in the image of `p` is the monomial `pₙ Xⁿ`.

## Main definitions

* `Polynomial.scaleAlgHom`: the substitution `X ↦ X T`.

## Main results

* `Polynomial.mapRingHom_toLaurent_scaleAlgHom`: it is the restriction of the comultiplication.
* `Polynomial.coeff_scaleAlgHom`: its coefficients.
-/

public section

open LaurentPolynomial (comulRingHom)
open scoped LaurentPolynomial

namespace Polynomial

variable (A : Type*) [CommSemiring A]

/-- The scaling substitution `X ↦ X T`, as an algebra homomorphism `A[X] → A[X][T;T⁻¹]`. -/
noncomputable def scaleAlgHom : A[X] →ₐ[A] A[X][T;T⁻¹] :=
  aeval (LaurentPolynomial.C X * LaurentPolynomial.T 1)

variable {A}

/-- The scaling substitution fixes the constants. -/
@[simp]
theorem scaleAlgHom_C (a : A) : scaleAlgHom A (C a) = LaurentPolynomial.C (C a) := by
  simp [scaleAlgHom]

/-- The scaling substitution sends `X` to `X T`. -/
@[simp]
theorem scaleAlgHom_X :
    scaleAlgHom A X = LaurentPolynomial.C (X : A[X]) * LaurentPolynomial.T 1 := by
  simp [scaleAlgHom]

/-- The scaling substitution is the restriction to polynomials of the comultiplication of the
Laurent polynomial ring. -/
@[simp]
theorem mapRingHom_toLaurent_scaleAlgHom (p : A[X]) :
    AddMonoidAlgebra.mapRingHom ℤ (toLaurent : A[X] →+* A[T;T⁻¹]) (scaleAlgHom A p) =
      comulRingHom A (toLaurent p) := by
  have h : ((AddMonoidAlgebra.mapRingHom ℤ (toLaurent : A[X] →+* A[T;T⁻¹])).comp
      (scaleAlgHom A : A[X] →+* A[X][T;T⁻¹])) = (comulRingHom A).comp toLaurent := by
    ext <;> simp
  exact RingHom.congr_fun h p

/-- The coefficient of `Tⁿ` in the image of `p` under `X ↦ X T` is the monomial `pₙ Xⁿ`. -/
@[simp]
theorem coeff_scaleAlgHom (p : A[X]) (m : ℤ) :
    (scaleAlgHom A p).coeff m = if 0 ≤ m then monomial m.toNat (p.coeff m.toNat) else 0 := by
  apply toLaurent_injective
  rw [← AddMonoidAlgebra.coeff_mapRingHom, mapRingHom_toLaurent_scaleAlgHom,
    LaurentPolynomial.coeff_comulRingHom]
  split_ifs with hm
  · lift m to ℕ using hm
    rw [LaurentPolynomial.coeff_toLaurent_natCast, Int.toNat_natCast, toLaurent_C_mul_T]
  · rw [LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp hm)]
    simp

end Polynomial
