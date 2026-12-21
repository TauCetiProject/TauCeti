/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Laurent polynomials over a localization

If `A` is the localization of `R` at `M`, then `A[T;T⁻¹]` is the localization of `R[T;T⁻¹]` at the
image of `M` under `LaurentPolynomial.C`. This is the analogue for Laurent polynomials of
`Polynomial.isLocalization`.

## Main results

* `LaurentPolynomial.isLocalization_map_C`: the statement above.
-/

public section

namespace LaurentPolynomial

/-- If `A` is the localization of `R` at `M`, then `A[T;T⁻¹]` is the localization of `R[T;T⁻¹]` at
the image of `M`, for the algebra structure given by the map on coefficients. -/
theorem isLocalization_map_C {R : Type*} [CommRing R] (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] :
    letI : Algebra R[T;T⁻¹] A[T;T⁻¹] := (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R A)).toAlgebra
    IsLocalization (M.map (C : R →+* R[T;T⁻¹])) A[T;T⁻¹] := by
  let _ : Algebra R[T;T⁻¹] A[T;T⁻¹] := (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R A)).toAlgebra
  let _ : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
  let _ : Algebra (Polynomial R) A[T;T⁻¹] :=
    ((algebraMap (Polynomial A) A[T;T⁻¹]).comp (algebraMap (Polynomial R) (Polynomial A))).toAlgebra
  have : IsScalarTower (Polynomial R) (Polynomial A) A[T;T⁻¹] := .of_algebraMap_eq' rfl
  have : IsScalarTower (Polynomial R) R[T;T⁻¹] A[T;T⁻¹] := by
    refine .of_algebraMap_eq' (Polynomial.ringHom_ext (fun r => ?_) ?_) <;>
      simp [RingHom.algebraMap_toAlgebra]
  have : IsLocalization (M.map (Polynomial.C : R →+* Polynomial R)) (Polynomial A) :=
    Polynomial.isLocalization M A
  have : IsLocalization (Algebra.algebraMapSubmonoid (Polynomial A)
      (Submonoid.powers (Polynomial.X : Polynomial R))) A[T;T⁻¹] := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    convert LaurentPolynomial.isLocalization (R := A)
    exact Polynomial.map_X _
  convert IsLocalization.commutes R[T;T⁻¹] (Polynomial A) A[T;T⁻¹]
    (Submonoid.powers (Polynomial.X : Polynomial R)) (M.map (Polynomial.C : R →+* Polynomial R))
  ext p
  simp [Algebra.algebraMapSubmonoid, Submonoid.mem_map]

end LaurentPolynomial
