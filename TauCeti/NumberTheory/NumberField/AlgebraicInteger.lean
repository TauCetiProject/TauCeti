/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Data.Int.Divisibility

/-!
# Vanishing of algebraic integers

`NumberField.RingOfIntegers.eq_zero_of_infinite_ideal_contractions_le_span` uses the
constant coefficient of the minimal polynomial and `Int.eq_zero_of_infinite_dvd`
to detect zero in the ring of integers.
-/

public section

namespace NumberField.RingOfIntegers

/-- If an integral element of a commutative `ℤ`-algebra belongs to an ideal, then
the constant coefficient of its minimal polynomial belongs to the contracted ideal. -/
theorem minpoly_coeff_zero_mem_under {A : Type*} [CommRing A] [Algebra ℤ A]
    (x : A) (I : Ideal A) (h : x ∈ I) :
    (minpoly ℤ x).coeff 0 ∈ I.under ℤ := by
  have hqx : Ideal.Quotient.mkₐ ℤ I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hroot : Polynomial.aeval (Ideal.Quotient.mkₐ ℤ I x) (minpoly ℤ x) = 0 :=
    minpoly.aeval_algHom ℤ (Ideal.Quotient.mkₐ ℤ I) x
  rw [hqx, ← Polynomial.coeff_zero_eq_aeval_zero'] at hroot
  rw [← (Ideal.Quotient.mkₐ ℤ I).commutes, Ideal.Quotient.mkₐ_eq_mk] at hroot
  exact (Ideal.mem_under _ _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hroot)

/-- An algebraic integer is zero if it belongs to a prime ideal above each of infinitely
many rational primes. More generally, the ambient field need not be a number field,
and neither the natural numbers nor the ideals need be prime: each contracted ideal
need only be contained in the corresponding principal ideal of `ℤ`. -/
theorem eq_zero_of_infinite_ideal_contractions_le_span {K : Type*} [Field K]
    (x : 𝓞 K) {s : Set ℕ} (hs : s.Infinite)
    (h : ∀ p ∈ s, ∃ I : Ideal (𝓞 K), x ∈ I ∧ I.under ℤ ≤ Ideal.span {(p : ℤ)}) :
    x = 0 := by
  have hdvd (p : ℕ) (hp : p ∈ s) : (p : ℤ) ∣ (minpoly ℤ x).coeff 0 := by
    obtain ⟨I, hx, hI⟩ := h p hp
    have hmem := minpoly_coeff_zero_mem_under x I hx
    exact Ideal.mem_span_singleton.mp (hI hmem)
  have hc : (minpoly ℤ x).coeff 0 = 0 :=
    Int.eq_zero_of_infinite_dvd ((minpoly ℤ x).coeff 0) hs hdvd
  have hassoc : Associated Polynomial.X (minpoly ℤ x) :=
    Polynomial.irreducible_X.associated_of_dvd (minpoly.irreducible x.isIntegral)
      (Polynomial.X_dvd_iff.mpr hc)
  have heq : Polynomial.X = minpoly ℤ x :=
    Polynomial.eq_of_monic_of_associated Polynomial.monic_X (minpoly.monic x.isIntegral) hassoc
  simpa only [← heq, Polynomial.aeval_X] using minpoly.aeval ℤ x

end NumberField.RingOfIntegers
