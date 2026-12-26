/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
import TauCeti.RingTheory.Polynomial.Monic.Divisors

/-!
# Weil roots of a polynomial

For a polynomial `P` over a commutative ring `R` and a natural number `r`, the set
`TauCeti.weilRoots r P` of *Weil roots* consists of the monic polynomials `Q` over `R` whose
`r`-th Weil power `TauCeti.weilPower` is `P`. It describes the candidates for the characteristic
polynomial of Frobenius over the base field when that over the extension of degree `r` is `P`.
These are polynomial models: it is not claimed that every member comes from an abelian variety.

## Main results

* `TauCeti.weilRoots_finite`: over a domain and for `0 < r`, there are only finitely many
  Weil roots.
* `TauCeti.isWeilPolynomial_iff_of_mem_weilRoots`: for `0 < r`, a Weil root of `P` is a Weil
  `q`-polynomial if and only if `P` is a Weil `q ^ r`-polynomial.
* `TauCeti.weilRoots_one_left`, `TauCeti.weilRoots_one_right`: the Weil roots at exponent one and
  those of the polynomial `1`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R] {P Q : R[X]} {r : ℕ}

/-- The Weil roots of `P` at exponent `r`: the monic polynomials whose `r`-th Weil power
is `P`. -/
def weilRoots (r : ℕ) (P : R[X]) : Set R[X] :=
  {Q | ∃ hQ : Q.Monic, weilPower hQ r = P}

/-- A polynomial is a Weil root of `P` if it is monic and its `r`-th Weil power is `P`. -/
@[simp]
theorem mem_weilRoots : Q ∈ weilRoots r P ↔ ∃ hQ : Q.Monic, weilPower hQ r = P := by
  rw [weilRoots, Set.mem_ofPred_eq]

/-- Weil roots are monic. -/
theorem monic_of_mem_weilRoots (h : Q ∈ weilRoots r P) : Q.Monic :=
  (mem_weilRoots.mp h).1

/-- A Weil root of `P` has the degree of `P`. -/
theorem natDegree_eq_of_mem_weilRoots (h : Q ∈ weilRoots r P) : Q.natDegree = P.natDegree := by
  obtain ⟨hQ, rfl⟩ := mem_weilRoots.mp h
  rw [natDegree_weilPower]

/-- A polynomial that is not monic has no Weil roots. -/
theorem weilRoots_eq_empty_of_not_monic (hP : ¬P.Monic) (r : ℕ) : weilRoots r P = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Q h ↦ hP ?_
  obtain ⟨hQ, rfl⟩ := mem_weilRoots.mp h
  exact monic_weilPower hQ r

/-- The only Weil root of a monic polynomial `P` at exponent one is `P`. -/
@[simp]
theorem weilRoots_one_left (hP : P.Monic) : weilRoots 1 P = {P} := by
  ext Q
  rw [mem_weilRoots, Set.mem_singleton_iff]
  refine ⟨fun ⟨hQ, h⟩ ↦ ?_, ?_⟩
  · rwa [weilPower_one] at h
  · rintro rfl
    exact ⟨hP, weilPower_one hP⟩

/-- The only Weil root of the polynomial `1`, at every exponent, is `1`. -/
@[simp]
theorem weilRoots_one_right (r : ℕ) : weilRoots r (1 : R[X]) = {1} := by
  ext Q
  rw [Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact eq_one_of_monic_natDegree_zero (monic_of_mem_weilRoots h)
      ((natDegree_eq_of_mem_weilRoots h).trans natDegree_one)
  · rintro rfl
    exact mem_weilRoots.mpr ⟨monic_one, weilPower_monic_one r⟩

/-- **Finiteness of Weil roots.** Over a commutative domain, a polynomial has only finitely many
Weil roots at a positive exponent `r`: each of them divides `P(X ^ r)`. -/
theorem weilRoots_finite [IsDomain R] (hr : 0 < r) (P : R[X]) : (weilRoots r P).Finite := by
  by_cases hP : P.Monic
  · refine (finite_setOf_monic_dvd ((expand_ne_zero hr).mpr hP.ne_zero)).subset fun Q h ↦ ?_
    obtain ⟨hQ, rfl⟩ := mem_weilRoots.mp h
    exact ⟨hQ, dvd_expand_weilPower hQ r⟩
  · simp [weilRoots_eq_empty_of_not_monic hP]

/-- For `0 < r`, a Weil root `Q` of `P` is a Weil `q`-polynomial if and only if `P` is a Weil
`q ^ r`-polynomial. -/
theorem isWeilPolynomial_iff_of_mem_weilRoots {q : ℕ} {P Q : ℤ[X]} (hr : 0 < r)
    (h : Q ∈ weilRoots r P) : IsWeilPolynomial q Q ↔ IsWeilPolynomial (q ^ r) P := by
  obtain ⟨hQ, rfl⟩ := mem_weilRoots.mp h
  exact (isWeilPolynomial_weilPower_iff hQ hr).symm

end TauCeti
