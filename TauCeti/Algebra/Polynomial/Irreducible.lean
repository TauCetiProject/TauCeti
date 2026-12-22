/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import TauCeti.Algebra.Group.Irreducible.Defs

/-!
# Irreducible polynomials over a nontrivial ring

If the polynomial ring `D[X]` has an irreducible element, then `D` is not the zero ring, since
over the zero ring every polynomial is a unit. Over a domain, an irreducible polynomial whose
`natDegree` is not `1` has a nonzero constant coefficient.
-/

public section

open Polynomial

namespace Irreducible

/-- If `D[X]` has an irreducible element then `D` is not the zero ring. -/
theorem nontrivial_coeff {D : Type*} [Semiring D] {q : D[X]} (hq : Irreducible q) :
    Nontrivial D :=
  Polynomial.nontrivial_iff.1 hq.nontrivial

/-- Over a domain, an irreducible polynomial whose `natDegree` is not `1` has a nonzero constant
coefficient. -/
theorem coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R] {P : R[X]} (hP : Irreducible P)
    (hdeg : P.natDegree ≠ 1) : P.coeff 0 ≠ 0 := fun h0 ↦ hdeg <| by
  -- `X` divides `P`, so `P` is associated to `X`
  rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (irreducible_X.associated_of_dvd hP (X_dvd_iff.mpr h0))), natDegree_X]

end Irreducible
