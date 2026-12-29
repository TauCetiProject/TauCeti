/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic

/-!
# Laurent rings in finitely many variables are finitely generated

The Laurent ring `TauCeti.LaurentRing R K` is the group algebra of the exponent group `K →₀ ℤ`,
which is finitely generated when `K` is finite. So the Laurent ring in finitely many variables
is a finitely generated `R`-algebra, and Mathlib's results on finite type algebras apply to it:
it is Noetherian over a Noetherian ring, and a Jacobson ring over a field.

## Main results

* `TauCeti.LaurentRing.finiteType`: the Laurent ring in finitely many variables over `R` is a
  finitely generated `R`-algebra.
-/

public section

namespace TauCeti.LaurentRing

/-- The Laurent ring in finitely many variables over `R` is a finitely generated `R`-algebra. -/
instance finiteType {R K : Type*} [CommRing R] [Finite K] :
    Algebra.FiniteType R (LaurentRing R K) :=
  have : IsAddFG (K →₀ ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  inferInstance

end TauCeti.LaurentRing
