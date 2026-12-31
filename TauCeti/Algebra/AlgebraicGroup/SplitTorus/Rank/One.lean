/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# The rank-one split torus is the multiplicative group

The split torus on an index type `ι` has coordinate ring `R[Multiplicative (ι →₀ ℤ)]`, and the
multiplicative group has coordinate ring the Laurent polynomials over `R`. When `ι` has exactly one
element, the two are isomorphic as bialgebras, by reading off the exponent at that element.

## Main definitions

* `TauCeti.SplitTorus.rankOneBialgEquiv`: the bialgebra equivalence between the two coordinate
  rings.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

namespace TauCeti.SplitTorus

variable (R ι : Type*) [CommSemiring R] [Unique ι]

/-- The coordinate ring of the split torus on a one-element index type is the ring of Laurent
polynomials, as a bialgebra. -/
noncomputable def rankOneBialgEquiv :
    MonoidAlgebra R (Multiplicative (ι →₀ ℤ)) ≃ₐc[R] LaurentPolynomial R :=
  (MonoidAlgebra.domCongrBialgEquiv R R
      (AddEquiv.toMultiplicative (Finsupp.uniqueAddEquiv default))).trans
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm

/-- The rank-one equivalence sends the monomial at a character to the monomial at its only
exponent. -/
@[simp]
theorem rankOneBialgEquiv_single (m : Multiplicative (ι →₀ ℤ)) (a : R) :
    rankOneBialgEquiv R ι (MonoidAlgebra.single m a) =
      LaurentPolynomial.C a * LaurentPolynomial.T (m.toAdd default) := by
  simp [rankOneBialgEquiv]

/-- The inverse of the rank-one equivalence sends `T ^ n` to the character with exponent `n`. -/
@[simp]
theorem rankOneBialgEquiv_symm_T (n : ℤ) :
    (rankOneBialgEquiv R ι).symm (LaurentPolynomial.T n) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single default n)) 1 :=
  (rankOneBialgEquiv R ι).injective (by simp)

end TauCeti.SplitTorus
