/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Basic
import Mathlib.NumberTheory.MahlerMeasure
import TauCeti.NumberTheory.WeilPolynomial.MahlerMeasure

/-!
# Weil `1`-polynomials are products of cyclotomic polynomials

A Weil `1`-polynomial is a monic integer polynomial all of whose complex roots lie on the unit
circle. Kronecker's theorem says that such a polynomial is a product of cyclotomic polynomials:
its roots are algebraic integers all of whose conjugates have absolute value one, hence roots of
unity. This file proves the classification
`TauCeti.isWeilPolynomial_one_iff_exists_eq_prod_cyclotomic`.

The proof reduces to Mathlib's form of Kronecker's theorem for the Mahler measure,
`Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one`: a Weil `1`-polynomial has Mahler measure one
(`TauCeti.IsWeilPolynomial.mahlerMeasure_map`) and constant term `±1`
(`TauCeti.IsWeilPolynomial.coeff_zero_sq`), so it is divisible by a cyclotomic polynomial, and the
quotient is again a Weil `1`-polynomial.

## References

* L. Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, J. Reine Angew.
  Math. 53 (1857), 173–175.
-/

public section

namespace TauCeti

open Polynomial

/-- Every cyclotomic polynomial is a Weil `1`-polynomial: its roots are roots of unity. -/
theorem isWeilPolynomial_cyclotomic (n : ℕ) : IsWeilPolynomial 1 (cyclotomic n ℤ) := by
  refine ⟨cyclotomic.monic n ℤ, fun z hz ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hz
  have : NeZero n := ⟨hn⟩
  rw [aroots_def, map_cyclotomic, mem_roots (cyclotomic_ne_zero n ℂ), isRoot_cyclotomic_iff] at hz
  rw [hz.norm'_eq_one hn, Nat.cast_one, Real.sqrt_one]

/-- A product of cyclotomic polynomials is a Weil `1`-polynomial. -/
theorem isWeilPolynomial_multiset_prod_cyclotomic (s : Multiset ℕ) :
    IsWeilPolynomial 1 (s.map (cyclotomic · ℤ)).prod :=
  isWeilPolynomial_multiset_prod <| by simpa using fun n _ ↦ isWeilPolynomial_cyclotomic n

/-- **Kronecker's theorem**: a Weil `1`-polynomial is a product of cyclotomic polynomials
`cyclotomic n ℤ` with `0 < n`. -/
theorem IsWeilPolynomial.exists_eq_prod_cyclotomic {P : ℤ[X]} (hP : IsWeilPolynomial 1 P) :
    ∃ s : Multiset ℕ, (∀ n ∈ s, 0 < n) ∧ P = (s.map (cyclotomic · ℤ)).prod := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ d ih =>
  rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨0, by simp, by simpa using eq_one_of_monic_natDegree_zero hP.monic hd⟩
  have hmahler : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    simpa using hP.mahlerMeasure_map
  -- `X` does not divide `P`, since the constant term of `P` squares to `1`.
  have hX : ¬ X ∣ P := by
    rw [X_dvd_iff]
    intro h0
    simpa [h0] using hP.coeff_zero_sq
  have hdeg : P.degree ≠ 0 := by
    rwa [Ne, degree_eq_natDegree hP.monic.ne_zero, hd, Nat.cast_eq_zero]
  obtain ⟨n, hn, Q, rfl⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one hmahler hX hdeg
  have hQ : Q.Monic := (cyclotomic.monic n ℤ).of_mul_monic_left hP.monic
  have hQd : Q.natDegree < d := by
    rw [← hd, (cyclotomic.monic n ℤ).natDegree_mul hQ, natDegree_cyclotomic]
    have := Nat.totient_pos.mpr hn
    omega
  obtain ⟨s, hs, rfl⟩ := ih _ hQd (hP.of_dvd hQ (dvd_mul_left _ _)) rfl
  refine ⟨n ::ₘ s, ?_, by simp⟩
  simpa [Multiset.forall_mem_cons] using ⟨hn, hs⟩

/-- **Kronecker's theorem**: the Weil `1`-polynomials, that is the monic integer polynomials all
of whose complex roots lie on the unit circle, are exactly the products of cyclotomic
polynomials. -/
theorem isWeilPolynomial_one_iff_exists_eq_prod_cyclotomic {P : ℤ[X]} :
    IsWeilPolynomial 1 P ↔ ∃ s : Multiset ℕ, P = (s.map (cyclotomic · ℤ)).prod := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · obtain ⟨s, -, hs⟩ := hP.exists_eq_prod_cyclotomic
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact isWeilPolynomial_multiset_prod_cyclotomic s

end TauCeti
