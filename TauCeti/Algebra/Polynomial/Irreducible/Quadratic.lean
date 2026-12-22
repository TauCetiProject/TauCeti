/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.Minpoly.Dvd

/-!
# The polynomial `X ^ 2 - a` over a domain

Over a domain `R`, the monic polynomial `X ^ 2 - a` is irreducible exactly when it has no root,
that is, when `a : R` is not a square. Suppose in addition that `R` is integrally closed, that `a`
is not a square, and that `x` is a square root of `a` in a faithful `R`-algebra `S`, that is, the
coefficient map `R → S` is injective. Then a polynomial over `R` vanishes at `x` exactly when
`X ^ 2 - a` divides it. The algebra `S` may have zero divisors and need not be commutative.

## Main statements

* `Polynomial.irreducible_X_sq_sub_C_iff_of_isDomain`: over a domain, `X ^ 2 - a` is irreducible
  exactly when `a` is not a square.
* `Polynomial.aeval_eq_zero_iff_X_sq_sub_C_dvd`: over an integrally closed domain `R`, if `a` is
  not a square and `x ^ 2 = a` in a faithful `R`-algebra, a polynomial vanishes at `x` exactly when
  `X ^ 2 - a` divides it.
* `Polynomial.Monic.eq_X_sq_sub_C_of_irreducible_of_aeval_eq_zero`: under the same hypotheses, the
  only monic irreducible polynomial over `R` that vanishes at `x` is `X ^ 2 - a`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {a : R}

/-- Over a domain, `X ^ 2 - a` is irreducible exactly when `a` is not a square. -/
theorem irreducible_X_sq_sub_C_iff_of_isDomain : Irreducible (X ^ 2 - C a) ↔ ¬IsSquare a := by
  have hdeg : (X ^ 2 - C a).natDegree = 2 := natDegree_X_pow_sub_C a
  rw [(monic_X_pow_sub_C a two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge
    (hdeg.trans_le (by decide))]
  exact nthRoots_two_eq_zero_iff

variable [IsIntegrallyClosed R]
variable {S : Type*} [Ring S] [Algebra R S] [FaithfulSMul R S]

/-- Let `R` be an integrally closed domain, `a : R` not a square, and `x` a square root of `a` in a
faithful `R`-algebra. A polynomial over `R` vanishes at `x` exactly when `X ^ 2 - a` divides it. -/
theorem aeval_eq_zero_iff_X_sq_sub_C_dvd (ha : ¬IsSquare a) {x : S} (hx : x ^ 2 = algebraMap R S a)
    {P : R[X]} : aeval x P = 0 ↔ X ^ 2 - C a ∣ P := by
  have hroot : aeval x (X ^ 2 - C a) = 0 := by simp [hx]
  exact ⟨(monic_X_pow_sub_C a two_ne_zero).dvd_of_irreducible_of_aeval_eq_zero
    (irreducible_X_sq_sub_C_iff_of_isDomain.2 ha) hroot,
    fun h ↦ aeval_eq_zero_of_dvd_aeval_eq_zero h hroot⟩

/-- Let `R` be an integrally closed domain, `a : R` not a square, and `x` a square root of `a` in a
faithful `R`-algebra. The only monic irreducible polynomial over `R` that vanishes at `x` is
`X ^ 2 - a`. -/
theorem Monic.eq_X_sq_sub_C_of_irreducible_of_aeval_eq_zero {P : R[X]} (hP : P.Monic)
    (hirr : Irreducible P) (ha : ¬IsSquare a) {x : S} (hx : x ^ 2 = algebraMap R S a)
    (h : aeval x P = 0) : P = X ^ 2 - C a :=
  (eq_of_monic_of_associated (monic_X_pow_sub_C a two_ne_zero) hP
    ((irreducible_X_sq_sub_C_iff_of_isDomain.2 ha).associated_of_dvd hirr
      ((aeval_eq_zero_iff_X_sq_sub_C_dvd ha hx).1 h))).symm

end Polynomial
