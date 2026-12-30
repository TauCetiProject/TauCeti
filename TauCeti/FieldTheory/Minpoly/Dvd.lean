/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Irreducible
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
It follows from `Polynomial.Monic.dvd_of_aeval_eq_zero`. Over a GCD domain, an
irreducible polynomial that need not be monic still divides every polynomial with the same root.

Over an arbitrary domain `R` with fraction field `K`, a monic polynomial `f` with a root `x` in a
faithful `R`-algebra without zero divisors divides every polynomial over `R` vanishing at `x`
exactly when `f` is irreducible over `K`. Irreducibility over `R` is not enough: `X ^ 2 + 1` is
irreducible over `ℤ[2i]`, but `2 + 2i X` vanishes at `i`.

## Main results

* `minpoly.not_isUnit_aeval_of_dvd`: a factor `P` of positive degree of the minimal polynomial of
  `x` is not invertible at `x`.
* `minpoly.aeval_ne_zero_of_minpoly_eq_mul`: if `minpoly A x = q * h` with `q` monic and not a
  unit, then `h(x) ≠ 0`.
* `Polynomial.Monic.eq_minpoly_of_irreducible_of_aeval_eq_zero` identifies a monic irreducible
  polynomial over an integrally closed domain with the minimal polynomial of a root in a
  faithful algebra.
* `Polynomial.Monic.irreducible_map_iff_forall_dvd`: a monic polynomial over a domain is irreducible
  over the fraction field exactly when it divides every polynomial vanishing at a given root.
* `Irreducible.dvd_of_aeval_eq_zero`: over a GCD domain, an irreducible polynomial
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

/-- Let `R` be a domain with fraction field `K`, and let `f` be a monic polynomial over `R` with a
root `x` in a faithful `R`-algebra `A` without zero divisors. Then `f` is irreducible over `K`
exactly when it divides every polynomial over `R` vanishing at `x`.

The hypothesis that `A` has no zero divisors is needed: over a field, `X ^ 2` is reducible, but it
divides every polynomial vanishing at the class of `X` in `K[X] ⧸ (X ^ 2)`. The implication from
left to right holds without it, see `Polynomial.Monic.dvd_of_aeval_eq_zero`. -/
theorem irreducible_map_iff_forall_dvd {R A : Type*} (K : Type*) [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Semiring A] [NoZeroDivisors A]
    [Algebra R A] [FaithfulSMul R A] {f : R[X]} (hf : f.Monic) {x : A} (hx : aeval x f = 0) :
    Irreducible (f.map (algebraMap R K)) ↔ ∀ p : R[X], aeval x p = 0 → f ∣ p := by
  have hinj := IsFractionRing.injective R K
  have : IsDomain R := hinj.isDomain (algebraMap R K)
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hinj
  refine ⟨fun hirr p hp ↦ hf.dvd_of_aeval_eq_zero hirr hx hp, fun hdvd ↦ ?_⟩
  have hinjA := FaithfulSMul.algebraMap_injective R A
  have : Nontrivial A := hinjA.nontrivial
  -- `(f)` is the kernel of evaluation at `x`, so it is prime and contains no nonzero constant.
  have hker : Ideal.span {f} = RingHom.ker ((aeval x : R[X] →ₐ[R] A) : R[X] →+* A) := by
    ext p
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, RingHom.coe_coe]
    exact ⟨fun ⟨q, hq⟩ ↦ by rw [hq, map_mul, hx, zero_mul], hdvd p⟩
  have hprime : (Ideal.span {f}).IsPrime := hker ▸ RingHom.ker_isPrime _
  have hdisj : Disjoint ((nonZeroDivisors R).map (C : R →+* R[X]) : Set R[X])
      (Ideal.span {f} : Ideal R[X]) := by
    rw [hker, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    refine nonZeroDivisors.ne_zero hs (hinjA ?_)
    simpa using h
  -- Hence it stays prime in `K[X]`, the localization of `R[X]` at the nonzero constants.
  let := Polynomial.algebra R K
  have := Polynomial.isLocalization (nonZeroDivisors R) K
  have h := IsLocalization.isPrime_of_isPrime_disjoint
    ((nonZeroDivisors R).map (C : R →+* R[X])) K[X] _ hprime hdisj
  rw [Ideal.map_span, Set.image_singleton] at h
  exact ((Ideal.span_singleton_prime (hf.map _).ne_zero).1 h).irreducible

end Polynomial.Monic

/-- Over a GCD domain `R`, an irreducible polynomial with a root `x` in a faithful
algebra divides every polynomial with the root `x`. -/
theorem Irreducible.dvd_of_aeval_eq_zero {R B : Type*} [CommRing R] [IsGCDMonoid R]
    [Semiring B] [Algebra R B] [FaithfulSMul R B] {x : B} {q p : R[X]}
    (hq : Irreducible q) (hqx : aeval x q = 0) (hpx : aeval x p = 0) : q ∣ p := by
  have := hq.nontrivial_coeff
  have := IsGCDMonoid.isCancelMulZero (α := R)
  have : IsDomain R := {}
  have hinj := (injective_iff_map_eq_zero _).mp (FaithfulSMul.algebraMap_injective R B)
  have hprim := hq.isPrimitive (natDegree_pos_of_aeval_root hq.ne_zero hqx hinj).ne'
  -- otherwise `q` and `p` are coprime over the fraction field, and a combination of them is a
  -- nonzero constant
  by_contra hdvd
  obtain ⟨a, b, r, hr, hab⟩ := (isCoprime_map_algebraMap_iff (F := FractionRing R)).mp
    ((hprim.irreducible_iff_irreducible_map_fraction_map.mp hq).coprime_iff_not_dvd.mpr
      fun h ↦ hdvd (hprim.dvd_of_fraction_map_dvd_fraction_map h))
  exact hr (hinj r (by simpa [hqx, hpx] using (congrArg (aeval x) hab).symm))
