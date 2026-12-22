/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Polynomial.Irreducible.Quadratic

/-!
# Irreducible Weil polynomials with a real root

This file classifies the monic irreducible Weil `q`-polynomials with a real root, the factors
that have to be treated separately from the factors whose roots are all non-real.

## Main statements

* `TauCeti.IsWeilPolynomial.eq_sqrt_or_eq_neg_sqrt`: a real root of a Weil `q`-polynomial is
  `Real.sqrt q` or `-Real.sqrt q`.
* `TauCeti.isWeilPolynomial_X_sub_intCast_iff`: `X - r` is a Weil `q`-polynomial exactly when
  `r ^ 2 = q`.
* `TauCeti.isWeilPolynomial_X_sq_sub_natCast`: `X ^ 2 - q` is a Weil `q`-polynomial.
* `TauCeti.isWeilPolynomial_irreducible_real_root_iff`: the irreducible Weil `q`-polynomials with
  a real root are `X ^ 2 - q` if `q` is not a square, and `X - s`, `X + s` if `q = s ^ 2`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), 521–560, Chapter 2.
-/

public section

namespace TauCeti

open Polynomial

/-- A real root of a Weil `q`-polynomial is `Real.sqrt q` or `-Real.sqrt q`. -/
theorem IsWeilPolynomial.eq_sqrt_or_eq_neg_sqrt {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    {x : ℝ} (hx : aeval x P = 0) : x = Real.sqrt q ∨ x = -Real.sqrt q := by
  have hmem : (x : ℂ) ∈ P.aroots ℂ := by
    refine mem_aroots.mpr ⟨hP.monic.ne_zero, ?_⟩
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hx, map_zero]
  have hnorm := hP.norm_eq_of_mem_aroots hmem
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact eq_or_eq_neg_of_abs_eq hnorm

/-- The linear polynomial `X - r` is a Weil `q`-polynomial exactly when `r ^ 2 = q`. -/
@[simp]
theorem isWeilPolynomial_X_sub_intCast_iff {q : ℕ} {r : ℤ} :
    IsWeilPolynomial q (X - (r : ℤ[X])) ↔ r ^ 2 = q := by
  rw [← eq_intCast (C : ℤ →+* ℤ[X]) r]
  constructor
  · intro h
    have h0 := h.coeff_zero_sq
    rw [natDegree_X_sub_C, pow_one] at h0
    simpa using h0
  refine fun h ↦ ⟨monic_X_sub_C r, fun z hz ↦ ?_⟩
  rw [aroots_X_sub_C, Multiset.mem_singleton] at hz
  have hr : (r : ℝ) ^ 2 = q := by exact_mod_cast h
  rw [hz, eq_intCast, Complex.norm_intCast, ← hr, Real.sqrt_sq_eq_abs]

/-- The polynomial `X ^ 2 - q` is a Weil `q`-polynomial. -/
@[simp]
theorem isWeilPolynomial_X_sq_sub_natCast (q : ℕ) :
    IsWeilPolynomial q (X ^ 2 - (q : ℤ[X])) := by
  rw [← map_natCast (C : ℤ →+* ℤ[X]) q]
  refine ⟨monic_X_pow_sub_C _ two_ne_zero, fun z hz ↦ ?_⟩
  have hz2 : z ^ 2 = q := by simpa [sub_eq_zero] using (mem_aroots.mp hz).2
  rw [← Real.sqrt_sq (norm_nonneg z), ← norm_pow, hz2, Complex.norm_natCast]

/-- A polynomial is an irreducible Weil `q`-polynomial with a real root if and only if either `q`
is not a square and it is `X ^ 2 - q`, or `q = s ^ 2` and it is `X - s` or `X + s`. -/
theorem isWeilPolynomial_irreducible_real_root_iff {q : ℕ} {P : ℤ[X]} :
    IsWeilPolynomial q P ∧ Irreducible P ∧ (∃ x : ℝ, aeval x P = 0) ↔
      (¬IsSquare q ∧ P = X ^ 2 - (q : ℤ[X])) ∨
        ∃ s : ℕ, q = s ^ 2 ∧ (P = X - (s : ℤ[X]) ∨ P = X + (s : ℤ[X])) := by
  constructor
  · rintro ⟨hP, hirr, x, hx⟩
    have hx' := hP.eq_sqrt_or_eq_neg_sqrt hx
    by_cases hq : IsSquare q
    · obtain ⟨s, hs⟩ := hq
      rw [← sq] at hs
      have hsqrt : Real.sqrt q = s := by rw [hs, Nat.cast_pow, Real.sqrt_sq s.cast_nonneg]
      obtain ⟨r, hr, rfl⟩ : ∃ r : ℤ, (r = s ∨ r = -s) ∧ x = r := by
        rcases hx' with h | h
        · exact ⟨s, .inl rfl, by simp [h, hsqrt]⟩
        · exact ⟨-s, .inr rfl, by simp [h, hsqrt]⟩
      have heval : P.IsRoot r := isRoot_of_aeval_algebraMap_eq_zero (S := ℝ) (by rwa [eq_intCast])
      have hPr : X - C r = P := eq_of_monic_of_associated (monic_X_sub_C r) hP.monic
        ((irreducible_X_sub_C r).associated_of_dvd hirr (dvd_iff_isRoot.mpr heval))
      refine .inr ⟨s, hs, ?_⟩
      rcases hr with rfl | rfl
      · exact .inl (by simp [← hPr])
      · exact .inr (by simp [← hPr])
    · have hx2 : x ^ 2 = algebraMap ℤ ℝ q := by
        rcases hx' with h | h <;> simp [h]
      refine .inl ⟨hq, ?_⟩
      rw [← map_natCast (C : ℤ →+* ℤ[X]) q]
      exact hP.monic.eq_X_sq_sub_C_of_irreducible_of_aeval_eq_zero hirr
        (by rwa [Int.isSquare_natCast_iff]) hx2 hx
  · rintro (⟨hq, rfl⟩ | ⟨s, rfl, h⟩)
    · refine ⟨isWeilPolynomial_X_sq_sub_natCast q, ?_, Real.sqrt q, by simp⟩
      rwa [← map_natCast (C : ℤ →+* ℤ[X]) q,
        irreducible_X_sq_sub_C_iff_of_isDomain, Int.isSquare_natCast_iff]
    · obtain ⟨r, hr, rfl⟩ : ∃ r : ℤ, r ^ 2 = (s ^ 2 : ℕ) ∧ P = X - C r := by
        rcases h with rfl | rfl
        · exact ⟨s, by simp, by simp⟩
        · exact ⟨-s, by simp, by simp⟩
      exact ⟨by rwa [eq_intCast, isWeilPolynomial_X_sub_intCast_iff], irreducible_X_sub_C r,
        r, by simp⟩

end TauCeti
