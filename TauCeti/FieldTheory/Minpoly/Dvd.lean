/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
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
It follows from `Polynomial.Monic.dvd_of_aeval_eq_zero`.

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
  refine (hf.map _).irreducible_iff_natDegree.2 ⟨fun h ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · have : Nontrivial A := (FaithfulSMul.algebraMap_injective R A).nontrivial
    rw [map_injective _ hinj (h.trans (Polynomial.map_one _).symm), map_one] at hx
    exact one_ne_zero hx
  -- Clear the denominators of the two factors.
  have hclear (g : K[X]) : ∃ s : R, s ≠ 0 ∧ ∃ g' : R[X],
      g'.map (algebraMap R K) = C (algebraMap R K s) * g := by
    obtain ⟨s, hs, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
    exact ⟨s, nonZeroDivisors.ne_zero hs, _, by rw [h, ← smul_eq_C_mul, algebraMap_smul]⟩
  -- If `f` divides the cleared numerator of `g`, then `f` divides `g` over `K`.
  have hdeg {g : K[X]} (hg : g.Monic) {s : R} (hs : s ≠ 0) {g' : R[X]}
      (h : g'.map (algebraMap R K) = C (algebraMap R K s) * g) (h0 : aeval x g' = 0) :
      (f.map (algebraMap R K)).natDegree ≤ g.natDegree := by
    have hdvd' := Polynomial.map_dvd (algebraMap R K) (hdvd _ h0)
    have hs' : algebraMap R K s ≠ 0 := by simpa using hs
    rw [h, (isUnit_C.2 hs'.isUnit).dvd_mul_left] at hdvd'
    exact Polynomial.natDegree_le_of_dvd hdvd' hg.ne_zero
  obtain ⟨s, hs, a', ha'⟩ := hclear a
  obtain ⟨t, ht, b', hb'⟩ := hclear b
  have hmul : a' * b' = C (s * t) * f := by
    apply map_injective _ hinj
    simp only [Polynomial.map_mul, ha', hb', ← hab, map_C, map_mul]
    ring
  have h0 : aeval x a' * aeval x b' = 0 := by rw [← map_mul, hmul, map_mul, hx, mul_zero]
  have hsum := ha.natDegree_mul hb
  rw [hab] at hsum
  rcases mul_eq_zero.1 h0 with h | h
  · have := hdeg ha hs ha' h
    omega
  · have := hdeg hb ht hb' h
    omega

end Polynomial.Monic
