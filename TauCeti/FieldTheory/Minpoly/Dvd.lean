/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Factors of the minimal polynomial and divisibility

Let `x` be an element of a `k`-algebra `A`, integral over a field `k`. If a polynomial `P` of
positive degree divides the minimal polynomial of `x`, then `P(x)` is not invertible in `A`:
writing `minpoly k x = P * Q`, invertibility of `P(x)` would force `Q(x) = 0` with
`deg Q < deg (minpoly k x)`. Applied to an endomorphism `g` of a finite-dimensional vector space and
an irreducible factor `P` of its minimal polynomial, this says that `P(g)` has a nonzero kernel.

Over an integrally closed domain `R`, a monic irreducible polynomial is the minimal polynomial
of any of its roots in a faithful `R`-algebra, which need not embed into an algebra over a field.
It follows from `Polynomial.Monic.dvd_of_aeval_eq_zero`. Over a unique factorization domain, an
irreducible polynomial that need not be monic still divides every polynomial with the same root.

## Main results

* `minpoly.not_isUnit_aeval_of_dvd`: a factor `P` of positive degree of the minimal polynomial of
  `x` is not invertible at `x`.
* `minpoly.aeval_ne_zero_of_minpoly_eq_mul`: if `minpoly A x = q * h` with `q` monic and not a
  unit, then `h(x) ≠ 0`.
* `Polynomial.Monic.eq_minpoly_of_irreducible_of_aeval_eq_zero` identifies a monic irreducible
  polynomial over an integrally closed domain with the minimal polynomial of a root in a
  faithful algebra.
* `Irreducible.dvd_of_aeval_eq_zero`: over a unique factorization domain, an irreducible polynomial
  divides every polynomial that shares a root with it in a faithful algebra.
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

/-- Over an integrally closed domain, a monic irreducible polynomial with a root in a
faithful algebra is the root's minimal polynomial. The algebra may have zero divisors
and need not be commutative. -/
theorem eq_minpoly_of_irreducible_of_aeval_eq_zero {R B : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Ring B] [Algebra R B] [FaithfulSMul R B] {f : R[X]}
    (hf : f.Monic) (hirr : Irreducible f) {x : B} (hx : aeval x f = 0) :
    f = minpoly R x := by
  refine minpoly.unique' R x hf hx fun q hq => or_iff_not_imp_left.mpr fun hn hroot => ?_
  exact hf.not_dvd_of_degree_lt hn hq (hf.dvd_of_aeval_eq_zero (F := R)
    (by rwa [Algebra.algebraMap_self, map_id]) hx hroot)

end Polynomial.Monic

/-- Over a unique factorization domain `R`, an irreducible polynomial with a root `x` in a faithful
algebra divides every polynomial with the root `x`. -/
theorem Irreducible.dvd_of_aeval_eq_zero {R B : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Semiring B] [Algebra R B] [FaithfulSMul R B] {x : B} {q p : R[X]}
    (hq : Irreducible q) (hqx : aeval x q = 0) (hpx : aeval x p = 0) : q ∣ p := by
  have hinj := (injective_iff_map_eq_zero _).mp (FaithfulSMul.algebraMap_injective R B)
  have hprim := hq.isPrimitive (natDegree_pos_of_aeval_root hq.ne_zero hqx hinj).ne'
  have := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid R))
  -- otherwise `q` and `p` are coprime over the fraction field, and a combination of them is a
  -- nonzero constant
  by_contra hdvd
  obtain ⟨a, b, r, hr, hab⟩ := (isCoprime_map_algebraMap_iff (F := FractionRing R)).mp
    ((hprim.irreducible_iff_irreducible_map_fraction_map.mp hq).coprime_iff_not_dvd.mpr
      fun h ↦ hdvd (hprim.dvd_of_fraction_map_dvd_fraction_map h))
  exact hr (hinj r (by simpa [hqx, hpx] using (congrArg (aeval x) hab).symm))
