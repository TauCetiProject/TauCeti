/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Polynomial.Irreducible
import TauCeti.FieldTheory.Minpoly.Dvd

/-!
# Irreducible Weil polynomials with a real root

This file classifies the monic irreducible Weil `q`-polynomials with a real root, the factors
that have to be treated separately from the factors whose roots are all non-real.

## Main statements

* `TauCeti.isWeilPolynomial_irreducible_real_root_iff`: the irreducible Weil `q`-polynomials with
  a real root are `X ^ 2 - q` if `q` is not a square, and `X - s`, `X + s` if `q = s ^ 2`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), 521–560, Chapter 2.
-/

public section

open Polynomial

namespace TauCeti

/-- A polynomial is an irreducible Weil `q`-polynomial with a real root if and only if either `q`
is not a square and it is `X ^ 2 - q`, or `q = s ^ 2` and it is `X - s` or `X + s`. -/
theorem isWeilPolynomial_irreducible_real_root_iff {q : ℕ} {P : ℤ[X]} :
    IsWeilPolynomial q P ∧ Irreducible P ∧ (∃ x : ℝ, aeval x P = 0) ↔
      (¬IsSquare q ∧ P = X ^ 2 - (q : ℤ[X])) ∨
        ∃ s : ℕ, q = s ^ 2 ∧ (P = X - (s : ℤ[X]) ∨ P = X + (s : ℤ[X])) := by
  constructor
  · rintro ⟨hP, hirr, x, hx⟩
    have hx' := hP.eq_sqrt_or_eq_neg_sqrt hx
    have hmin := hP.monic.eq_minpoly_of_irreducible_of_aeval_eq_zero hirr hx
    by_cases hq : IsSquare q
    · obtain ⟨s, hs⟩ := hq.exists_sq
      have hsqrt : Real.sqrt q = s := by rw [hs, Nat.cast_pow, Real.sqrt_sq s.cast_nonneg]
      obtain ⟨r, hr, rfl⟩ : ∃ r : ℤ, (r = s ∨ r = -s) ∧ x = r := by
        rcases hx' with h | h
        · exact ⟨s, .inl rfl, by simp [h, hsqrt]⟩
        · exact ⟨-s, .inr rfl, by simp [h, hsqrt]⟩
      have hPr : P = X - C r := by
        rw [hmin, ← eq_intCast (algebraMap ℤ ℝ) r]
        exact minpoly.eq_X_sub_C_of_algebraMap_inj r (FaithfulSMul.algebraMap_injective ℤ ℝ)
      refine .inr ⟨s, hs, ?_⟩
      rcases hr with rfl | rfl
      · exact .inl (by simp [hPr])
      · exact .inr (by simp [hPr])
    · have hx2 : x ^ 2 = algebraMap ℤ ℝ q := by
        rcases hx' with h | h <;> simp [h]
      have hirr2 : Irreducible (X ^ 2 - C (q : ℤ)) :=
        Polynomial.irreducible_X_sq_sub_C_iff_of_isDomain.2 (by rwa [Int.isSquare_natCast_iff])
      refine .inl ⟨hq, ?_⟩
      rw [hmin, ← map_natCast (C : ℤ →+* ℤ[X]) q]
      exact ((monic_X_pow_sub_C _ two_ne_zero).eq_minpoly_of_irreducible_of_aeval_eq_zero hirr2
        (x := x) (by simp [hx2])).symm
  · rintro (⟨hq, rfl⟩ | ⟨s, rfl, h⟩)
    · refine ⟨isWeilPolynomial_X_sq_sub_natCast q, ?_, Real.sqrt q, by simp⟩
      rwa [← map_natCast (C : ℤ →+* ℤ[X]) q,
        Polynomial.irreducible_X_sq_sub_C_iff_of_isDomain, Int.isSquare_natCast_iff]
    · obtain ⟨r, hr, rfl⟩ : ∃ r : ℤ, r ^ 2 = (s ^ 2 : ℕ) ∧ P = X - C r := by
        rcases h with rfl | rfl
        · exact ⟨s, by simp, by simp⟩
        · exact ⟨-s, by simp, by simp⟩
      exact ⟨by rwa [eq_intCast, isWeilPolynomial_X_sub_intCast_iff], irreducible_X_sub_C r,
        r, by simp⟩

end TauCeti
