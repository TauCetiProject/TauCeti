/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flatness of Laurent polynomials over polynomials

For a commutative ring `R`, the Laurent polynomial ring `R[T;T⁻¹]` is the localization of `R[X]`
away from `X` (`LaurentPolynomial.isLocalization`). So the inclusion `Polynomial.toLaurent` is flat
(`Polynomial.flat_toLaurent`).
-/

public section

open LaurentPolynomial

namespace Polynomial

/-- The inclusion of polynomials into Laurent polynomials is flat, being a localization. -/
theorem flat_toLaurent (R : Type*) [CommRing R] : (toLaurent : R[X] →+* R[T;T⁻¹]).Flat := by
  have h : algebraMap R[X] R[T;T⁻¹] = toLaurent := RingHom.ext algebraMap_eq_toLaurent
  rw [← h]
  exact RingHom.Flat.holdsForLocalizationAway _ (X : R[X])

end Polynomial
