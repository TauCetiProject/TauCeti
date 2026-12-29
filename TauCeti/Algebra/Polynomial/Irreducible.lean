/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
public import TauCeti.Algebra.Group.Irreducible.Defs

/-!
# Irreducible polynomials over a nontrivial ring

If the polynomial ring `D[X]` has an irreducible element, then `D` is not the zero ring, since
over the zero ring every polynomial is a unit. Over a domain, an irreducible polynomial whose
`natDegree` is not `1`, or which is monic and not `X`, has a nonzero constant coefficient. Over a
domain, `X ^ 2 - a` is irreducible exactly when `a` is not a square.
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

/-- A monic irreducible polynomial other than `X` over a domain has a nonzero constant
coefficient. -/
theorem coeff_zero_ne_zero_of_ne_X {R : Type*} [CommRing R] [IsDomain R] {P : R[X]}
    (hP : Irreducible P) (hPm : P.Monic) (hPX : P ≠ X) : P.coeff 0 ≠ 0 := fun h ↦
  hPX (eq_of_monic_of_associated hPm monic_X
    (irreducible_X.associated_of_dvd hP (X_dvd_iff.2 h)).symm)

end Irreducible

namespace TauCeti.Polynomial

/-- Over a domain, `X ^ 2 - a` is irreducible exactly when `a` is not a square. For a field this
is Mathlib's `irreducible_X_sq_sub_C_iff_not_isSquare`. -/
theorem irreducible_X_sq_sub_C_iff_of_isDomain {R : Type*} [CommRing R] [IsDomain R] {a : R} :
    Irreducible (X ^ 2 - C a) ↔ ¬IsSquare a := by
  have hdeg : (X ^ 2 - C a).natDegree = 2 := natDegree_X_pow_sub_C a
  rw [(monic_X_pow_sub_C a two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge
    (hdeg.trans_le (by decide))]
  simpa only [nthRoots] using nthRoots_two_eq_zero_iff (r := a)

end TauCeti.Polynomial
