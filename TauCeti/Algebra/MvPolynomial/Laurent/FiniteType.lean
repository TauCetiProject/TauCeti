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
over a commutative semiring `R` is a finitely generated `R`-algebra, and over a ring Mathlib's
results on finite type algebras apply to it: it is Noetherian over a Noetherian ring, and a Jacobson
ring over a field.

## Main results

* `TauCeti.LaurentRing.finiteType`: the Laurent ring in finitely many variables over a finitely
  generated `R`-algebra, in particular over `R` itself, is a finitely generated `R`-algebra.
-/

public section

namespace TauCeti.LaurentRing

/-- The Laurent ring in finitely many variables over a finitely generated `R`-algebra `S`, for
instance over `S = R`, is a finitely generated `R`-algebra. -/
instance finiteType {R S K : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Algebra.FiniteType R S] [Finite K] : Algebra.FiniteType R (LaurentRing S K) := by
  -- `S[K →₀ ℤ]` is generated over `S` by a finite set of generators of the exponent group
  obtain ⟨s, hs⟩ := AddMonoid.isAddFG_iff.mp (Module.Finite.iff_addGroup_fg.1 inferInstance :
    IsAddFG (K →₀ ℤ))
  have : Algebra.FiniteType S (LaurentRing S K) :=
    .of_surjective (FreeAlgebra.lift S fun m : (s : Set (K →₀ ℤ)) ↦ AddMonoidAlgebra.of' S _ ↑m)
      (AddMonoidAlgebra.freeAlgebra_lift_of_surjective_of_closure hs)
  exact .trans (S := S) inferInstance this

end TauCeti.LaurentRing
