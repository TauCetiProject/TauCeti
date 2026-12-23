/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Coefficient extension for Laurent polynomials

For an `R`-algebra `A`, extending coefficients and including polynomials into Laurent polynomials
makes `A[T;T⁻¹]` an algebra over `R[X]`. This structure factors both through `A[X]` and through
`R[T;T⁻¹]`, and it makes `A[T;T⁻¹]` the localization of `A[X]` at the image of the powers of the
original variable. The instances are local, to avoid interfering with the usual polynomial algebra
structures, and are activated where coefficients change. The counterpart for Laurent series is
`TauCeti.RingTheory.LaurentSeries.BaseChange`.

## Main declarations

* `LaurentPolynomial.algebraPolynomialBaseChange`: the algebra structure `R[X] → A[T;T⁻¹]`.
* `LaurentPolynomial.isScalarTower_polynomial_baseChange`: the scalar tower
  `R[X] → A[X] → A[T;T⁻¹]`.
* `LaurentPolynomial.isScalarTower_laurentPolynomial_baseChange`: the scalar tower
  `R[X] → R[T;T⁻¹] → A[T;T⁻¹]`.
* `LaurentPolynomial.isLocalization_algebraMapSubmonoid_powers_X`: `A[T;T⁻¹]` is the localization
  of `A[X]` at the image of the powers of `X : R[X]`.
-/

public section

namespace LaurentPolynomial

open Polynomial

noncomputable section

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

attribute [local instance] Polynomial.algebra AddMonoidAlgebra.algebraAddMonoidAlgebra

/-- The scalar map from polynomials to Laurent polynomials over the new coefficient ring. -/
local instance (priority := low) algebraPolynomialBaseChange : Algebra R[X] A[T;T⁻¹] :=
  (Polynomial.toLaurent.comp (Polynomial.mapRingHom (algebraMap R A))).toAlgebra

/-- The base-change algebra map extends the coefficients and includes the resulting polynomial
into Laurent polynomials. -/
@[simp]
theorem algebraMap_polynomialBaseChange (p : R[X]) :
    algebraMap R[X] A[T;T⁻¹] p = toLaurent (Polynomial.mapRingHom (algebraMap R A) p) :=
  (rfl)

/-- Extending coefficients and then inverting the variable defines the scalar tower. -/
local instance isScalarTower_polynomial_baseChange : IsScalarTower R[X] A[X] A[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro p
    simp only [algebraMap_polynomialBaseChange, RingHom.comp_apply, Polynomial.algebraMap_def,
      LaurentPolynomial.algebraMap_eq_toLaurent])

/-- Inverting the variable and then extending coefficients gives the same scalar map. -/
local instance isScalarTower_laurentPolynomial_baseChange : IsScalarTower R[X] R[T;T⁻¹] A[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro p
    simpa only [algebraMap_polynomialBaseChange, RingHom.comp_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent, AddMonoidAlgebra.algebraMap_def]
      using DFunLike.congr_fun (LaurentPolynomial.toLaurent_comp_mapRingHom (algebraMap R A)) p)

/-- After coefficient extension, Laurent polynomials are the localization at the image of
the powers of the original polynomial variable. -/
local instance isLocalization_algebraMapSubmonoid_powers_X : IsLocalization
    (Algebra.algebraMapSubmonoid A[X] (Submonoid.powers (X : R[X]))) A[T;T⁻¹] := by
  simpa only [Algebra.algebraMapSubmonoid_powers, Polynomial.algebraMap_def, coe_mapRingHom,
    map_X] using
    (inferInstance : IsLocalization.Away (X : A[X]) A[T;T⁻¹])

end

end LaurentPolynomial
