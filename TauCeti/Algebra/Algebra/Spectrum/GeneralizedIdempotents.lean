/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.BigOperators.GroupWithZero.List

/-!
# Polynomial recovery of generalized weight idempotents

Suppose each member of a family of right factors is killed by a power of a corresponding
linear polynomial in an element of an algebra. When a chosen root differs from each other root
by a unit, coprime ideals give polynomials acting as the identity on the factors of one weight
and as zero on the others. Applying this in each coordinate recovers the joint weight factors
when they sum to one. The algebra may be noncommutative.

This is the polynomial projection argument used for cyclotomic Hecke weight spaces in
Brundan and Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda algebras*,
§§3.1 and 4.1.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {κ : Type*}

/-- If the chosen root differs by a unit from every other root, there is a polynomial
congruent to one modulo the chosen linear factor power and zero modulo the others.
The congruences depend only on the roots and exponents. -/
theorem exists_X_sub_C_pow_dvd_sub_one_and_forall_dvd [Finite κ]
    (a : κ → R) (N : κ → ℕ) (c : κ) (ha : ∀ d, d ≠ c → IsUnit (a d - a c)) :
    ∃ p : R[X], (X - C (a c)) ^ N c ∣ p - 1 ∧
      ∀ d, d ≠ c → (X - C (a d)) ^ N d ∣ p := by
  classical
  let := Fintype.ofFinite κ
  let J (d : κ) : Ideal R[X] := Ideal.span {(X - C (a d)) ^ N d}
  have hcop : IsCoprime (⨅ d ∈ Finset.univ.erase c, J d) (J c) :=
    (Ideal.isCoprime_biInf fun d hd ↦
      ((Ideal.isCoprime_span_singleton_iff _ _).2
        (isCoprime_X_sub_C_of_isUnit_sub (ha d (Finset.ne_of_mem_erase hd))).pow).symm).symm
  obtain ⟨p, hp, q, hq, heq⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨p, Ideal.mem_span_singleton.mp ?_, fun d hd ↦ Ideal.mem_span_singleton.mp ?_⟩
  · rw [← heq, sub_add_cancel_left]
    exact (J c).neg_mem hq
  · exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hp d) (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩)

variable {B : Type*} [Ring B] [Algebra R B]

/-- A polynomial congruent to a scalar modulo a linear factor power acts by that scalar
on any right factor killed by the corresponding power of the shifted coordinate. -/
theorem aeval_mul_eq_of_sub_pow_mul_eq_zero (x z : B) (a t : R) (N : ℕ) (p : R[X])
    (hp : (X - C a) ^ N ∣ p - C t)
    (hN : (x - algebraMap R B a) ^ N * z = 0) :
    aeval x p * z = algebraMap R B t * z := by
  obtain ⟨q, hq⟩ := hp
  have hkill : aeval x ((X - C a) ^ N) * z = 0 := by simpa using hN
  rw [mul_comm] at hq
  have h := congrArg (fun f : R[X] ↦ aeval x f * z) hq
  simpa only [map_sub, sub_mul, aeval_C, map_mul, mul_assoc, hkill, mul_zero, sub_eq_zero]
    using h

/-- When right factors with distinct joint weights sum to one, a product of polynomials
selecting a joint weight recovers its factor. In each coordinate the corresponding shifted
power must kill each right factor, and the selector must be congruent to one at the selected
factor power and zero at all the others. The product may list the coordinates in any order
as long as it includes every index. -/
theorem list_prod_map_aeval_eq_of_sub_pow_mul_eq_zero {ι σ : Type*} [Fintype ι]
    (x : σ → B) (e : ι → B) (w : ι → σ → κ) (hw : w.Injective)
    (he : ∑ i, e i = 1) (a : σ → κ → R) (N : σ → κ → ℕ)
    (hN : ∀ r i, (x r - algebraMap R B (a r (w i r))) ^ N r (w i r) * e i = 0)
    (j : ι) (p : σ → R[X])
    (hp : ∀ r, (X - C (a r (w j r))) ^ N r (w j r) ∣ p r - 1 ∧
      ∀ d, d ≠ w j r → (X - C (a r d)) ^ N r d ∣ p r)
    (rs : List σ) (hrs : ∀ r, r ∈ rs) :
    (rs.map fun r ↦ aeval (x r) (p r)).prod = e j := by
  classical
  have hact (i : ι) (r : σ) :
      aeval (x r) (p r) * e i = if w i r = w j r then e i else 0 := by
    by_cases h : w i r = w j r
    · have hdiv : (X - C (a r (w i r))) ^ N r (w i r) ∣ p r - C 1 := by
        simpa [h] using (hp r).1
      simpa [h] using aeval_mul_eq_of_sub_pow_mul_eq_zero _ _ _ _ _ _ hdiv (hN r i)
    · have hdiv : (X - C (a r (w i r))) ^ N r (w i r) ∣ p r - C 0 := by
        simpa using (hp r).2 _ h
      simpa [h] using aeval_mul_eq_of_sub_pow_mul_eq_zero _ _ _ _ _ _ hdiv (hN r i)
  have heq (i : ι) : (∀ r ∈ rs, w i r = w j r) ↔ i = j :=
    ⟨fun h ↦ hw (funext fun r ↦ h r (hrs r)), by rintro rfl; simp⟩
  rw [← mul_one ((rs.map fun r ↦ aeval (x r) (p r)).prod), ← he, Finset.mul_sum]
  simp [rs.prod_map_mul_eq_ite (fun r ↦ aeval (x r) (p r)) _ _
    (fun r _ ↦ hact _ r), heq]

end Polynomial
