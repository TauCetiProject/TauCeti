/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Laurent polynomials over a reduced ring

The ring `R[T;T⁻¹]` of Laurent polynomials over a reduced commutative ring `R` is reduced.

## Main results

* `LaurentPolynomial.instIsReduced`: `R[T;T⁻¹]` is reduced if `R` is.
-/

public section

open scoped LaurentPolynomial Polynomial

namespace LaurentPolynomial

/-- The Laurent polynomials over a reduced ring form a reduced ring. -/
instance instIsReduced {R : Type*} [CommRing R] [IsReduced R] : IsReduced R[T;T⁻¹] :=
  -- Mathlib has the instance for `MvPolynomial`, and `R[T;T⁻¹]` is a localization of `R[X]`.
  isReduced_localizationPreserves (.powers (Polynomial.X : R[X])) R[T;T⁻¹] <|
    isReduced_of_injective (MvPolynomial.uniqueAlgEquiv R Unit).symm (AlgEquiv.injective _)

end LaurentPolynomial
