/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Factors of the minimal polynomial and divisibility

Let `x` be an element of a `k`-algebra `A`, integral over a field `k`. If a polynomial `P` of
positive degree divides the minimal polynomial of `x`, then `P(x)` is not invertible in `A`:
writing `minpoly k x = P * Q`, invertibility of `P(x)` would force `Q(x) = 0` with
`deg Q < deg (minpoly k x)`. Applied to an endomorphism `g` of a finite-dimensional vector space and
an irreducible factor `P` of its minimal polynomial, this says that `P(g)` has a nonzero kernel.

Let `f` be a monic polynomial over a ring `R` with a root `x` in a nontrivial algebra over a field
`F` containing `R`. If `f` is irreducible over `F`, it is the minimal polynomial of `x` over `F`, so
it divides over `F` every polynomial over `R` vanishing at `x`. As `f` is monic, the divisibility
descends to `R`.

Over an integrally closed domain `R`, a monic irreducible polynomial is the minimal polynomial
of any of its roots in a faithful `R`-algebra. The resultant detects common roots without
requiring an embedding of the algebra into an algebra over a field.

## Main results

* `minpoly.not_isUnit_aeval_of_dvd`: a factor `P` of positive degree of the minimal polynomial of
  `x` is not invertible at `x`.
* `minpoly.aeval_ne_zero_of_minpoly_eq_mul`: if `minpoly A x = q * h` with `q` monic and not a
  unit, then `h(x) ≠ 0`.
* `Polynomial.Monic.dvd_of_aeval_eq_zero`: a monic polynomial over `R`, irreducible over a field
  containing `R`, divides every polynomial over `R` vanishing at one of its roots.
* `Polynomial.Monic.dvd_of_irreducible_of_aeval_eq_zero`: a monic irreducible polynomial over an
  integrally closed domain divides every polynomial vanishing at one of its roots in a faithful
  algebra.
* `Polynomial.Monic.eq_minpoly_of_irreducible_of_aeval_eq_zero` identifies a monic irreducible
  polynomial over an integrally closed domain with the minimal polynomial of a root in a
  faithful algebra.
-/

public section

open Polynomial

namespace minpoly

/-- If a polynomial `P` of positive degree divides the minimal polynomial of `x`, then `P(x)` is
not invertible. -/
theorem not_isUnit_aeval_of_dvd {k A : Type*} [Field k] [Ring A] [Algebra k A] {x : A}
    (hx : IsIntegral k x) {P : k[X]} (hP : 0 < P.natDegree) (h : P ∣ minpoly k x) :
    ¬IsUnit (Polynomial.aeval x P) := by
  intro hu
  obtain ⟨Q, hQ⟩ := h
  -- Then `Q(x) = 0`, although `Q` has smaller degree than the minimal polynomial.
  have hQ_zero : Polynomial.aeval x Q = 0 := by
    have h_min := minpoly.aeval k x
    rwa [hQ, map_mul, hu.mul_right_eq_zero] at h_min
  have hQ_ne : Q ≠ 0 := by
    rintro rfl
    exact minpoly.ne_zero hx (by simpa using hQ)
  have h_deg := natDegree_le_of_dvd (minpoly.dvd k x hQ_zero) hQ_ne
  rw [hQ, natDegree_mul (ne_zero_of_natDegree_gt hP) hQ_ne] at h_deg
  omega

/-- If the minimal polynomial of `x` factors as `q * h` with `q` monic and not a unit, then the
cofactor `h` does not vanish at `x`. -/
theorem aeval_ne_zero_of_minpoly_eq_mul {A B : Type*} [CommRing A] [Nontrivial A] [Ring B]
    [Algebra A B] {x : B} (hx : IsIntegral A x) {q h : A[X]} (hq : q.Monic) (hqu : ¬IsUnit q)
    (hh : minpoly A x = q * h) : Polynomial.aeval x h ≠ 0 := by
  have hm := hq.of_mul_monic_left (hh ▸ minpoly.monic hx)
  exact aeval_ne_zero_of_dvdNotUnit_minpoly hx hm ⟨hm.ne_zero, q, hqu, hh.trans (mul_comm _ _)⟩

end minpoly

namespace Polynomial.Monic

/-- Let `f` be a monic polynomial over `R` with a root `x` in a nontrivial algebra over a field `F`
containing `R`. If `f` is irreducible over `F`, it divides every polynomial over `R` vanishing at
`x`. -/
theorem dvd_of_aeval_eq_zero {R F A : Type*} [CommRing R] [Field F] [Algebra R F]
    [FaithfulSMul R F] [Ring A] [Nontrivial A] [Algebra R A] [Algebra F A] [IsScalarTower R F A]
    {f : R[X]} (hf : f.Monic) (hirr : Irreducible (f.map (algebraMap R F))) {x : A}
    (hfx : aeval x f = 0) {p : R[X]} (hp : aeval x p = 0) : f ∣ p := by
  rw [← map_dvd_map (algebraMap R F) (FaithfulSMul.algebraMap_injective R F) hf,
    minpoly.eq_of_irreducible_of_monic (x := x) hirr (by rw [aeval_map_algebraMap, hfx]) (hf.map _)]
  exact minpoly.dvd F x (by rw [aeval_map_algebraMap, hp])

/-- Over an integrally closed domain `R`, let `x` be a root of a monic irreducible polynomial `f`
in a faithful `R`-algebra. Then `f` divides every polynomial over `R` vanishing at `x`. The algebra
may have zero divisors and need not be commutative. -/
theorem dvd_of_irreducible_of_aeval_eq_zero {R B : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Ring B] [Algebra R B] [FaithfulSMul R B] {f : R[X]}
    (hf : f.Monic) (hirr : Irreducible f) {x : B} (hx : aeval x f = 0) {q : R[X]}
    (hq : aeval x q = 0) : f ∣ q := by
  -- Evaluating the Bézout identity at x kills the resultant even in a ring with zero
  -- divisors. Faithfulness then gives its vanishing in R.
  apply (hf.resultant_eq_zero_iff_dvd hirr).mp
  obtain ⟨p, r, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant f q le_rfl le_rfl
    (Or.inl (hf.natDegree_pos_of_not_isUnit hirr.not_isUnit).ne')
  apply_fun aeval x at h
  apply FaithfulSMul.algebraMap_injective R B
  simpa only [map_add, map_mul, hx, hq, zero_mul, zero_add, aeval_C, map_zero] using h.symm

/-- Over an integrally closed domain, a monic irreducible polynomial with a root in a
faithful algebra is the root's minimal polynomial. The algebra may have zero divisors
and need not be commutative. -/
theorem eq_minpoly_of_irreducible_of_aeval_eq_zero {R B : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Ring B] [Algebra R B] [FaithfulSMul R B] {f : R[X]}
    (hf : f.Monic) (hirr : Irreducible f) {x : B} (hx : aeval x f = 0) :
    f = minpoly R x := by
  refine minpoly.unique' R x hf hx fun q hq => or_iff_not_imp_left.mpr fun hn hroot => ?_
  exact hq.not_ge (degree_le_of_dvd (hf.dvd_of_irreducible_of_aeval_eq_zero hirr hx hroot) hn)

end Polynomial.Monic
