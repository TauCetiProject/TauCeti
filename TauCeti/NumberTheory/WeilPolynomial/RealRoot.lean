/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Irreducible Weil polynomials with a real root

This file classifies the monic irreducible Weil `q`-polynomials with a real root, the factors
that have to be treated separately from the factors whose roots are all non-real.

## Main statements

* `TauCeti.IsWeilPolynomial.eq_sqrt_or_eq_neg_sqrt`: a real root of a Weil `q`-polynomial is
  `Real.sqrt q` or `-Real.sqrt q`.
* `TauCeti.isWeilPolynomial_X_sub_C_iff`: `X - r` is a Weil `q`-polynomial exactly when
  `r ^ 2 = q`.
* `TauCeti.isWeilPolynomial_X_sq_sub_C`: `X ^ 2 - q` is a Weil `q`-polynomial.
* `TauCeti.irreducible_X_sq_sub_C_natCast`: if `q` is not a square, `X ^ 2 - q` is irreducible.
* `TauCeti.eq_X_sq_sub_C_of_irreducible_of_aeval_eq_zero`: if `q` is not a square, a monic
  irreducible integer polynomial that vanishes at a real square root of `q` is `X ^ 2 - q`.
* `TauCeti.isWeilPolynomial_irreducible_real_root_iff`: the irreducible Weil `q`-polynomials with
  a real root are `X ^ 2 - q` if `q` is not a square, and `X - s`, `X + s` if `q = s ^ 2`.
* `TauCeti.IsWeilPolynomial.eq_X_of_irreducible`: the only irreducible Weil `0`-polynomial is `X`.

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
theorem isWeilPolynomial_X_sub_C_iff {q : ℕ} {r : ℤ} :
    IsWeilPolynomial q (X - C r) ↔ r ^ 2 = q := by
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
theorem isWeilPolynomial_X_sq_sub_C (q : ℕ) : IsWeilPolynomial q (X ^ 2 - C (q : ℤ)) := by
  refine ⟨monic_X_pow_sub_C _ two_ne_zero, fun z hz ↦ ?_⟩
  have hz2 : z ^ 2 = q := by simpa [sub_eq_zero] using (mem_aroots.mp hz).2
  rw [← Real.sqrt_sq (norm_nonneg z), ← norm_pow, hz2, Complex.norm_natCast]

/-- If `q` is not a square, then `X ^ 2 - q` is irreducible over `ℤ`. -/
theorem irreducible_X_sq_sub_C_natCast {q : ℕ} (hq : ¬IsSquare q) :
    Irreducible (X ^ 2 - C (q : ℤ)) := by
  -- Gauss's lemma needs `ℤ` to be integrally closed
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  rw [(monic_X_pow_sub_C (q : ℤ) two_ne_zero).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)]
  have hmap : (X ^ 2 - C (q : ℤ)).map (algebraMap ℤ ℚ) = X ^ 2 - C (q : ℚ) := by simp
  rw [hmap]
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_X_pow_sub_C]; decide) fun x hx ↦ hq ?_
  have hx2 : x ^ 2 = q := by simpa [sub_eq_zero] using hx
  exact Rat.isSquare_natCast_iff.mp ⟨x, by rw [← hx2, sq]⟩

/-- If `q` is not a square, a monic irreducible integer polynomial with a real root `x` such that
`x ^ 2 = q` is `X ^ 2 - q`. -/
theorem eq_X_sq_sub_C_of_irreducible_of_aeval_eq_zero {q : ℕ} {P : ℤ[X]} (hq : ¬IsSquare q)
    (hmonic : P.Monic) (hirr : Irreducible P) {x : ℝ} (hx2 : x ^ 2 = q) (hx : aeval x P = 0) :
    P = X ^ 2 - C (q : ℤ) := by
  have hM : (X ^ 2 - C (q : ℤ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hMirr := irreducible_X_sq_sub_C_natCast hq
  have hxirr : Irrational x := by
    have hsqrt : Irrational (Real.sqrt q) := irrational_sqrt_natCast_iff.mpr hq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hx2.trans (Real.sq_sqrt (Nat.cast_nonneg q)).symm) with h | h
    · rwa [h]
    · rw [h]
      exact hsqrt.neg
  have hdeg : (P %ₘ (X ^ 2 - C (q : ℤ))).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt P hM hMirr.ne_one
    rw [natDegree_X_pow_sub_C] at this
    omega
  obtain ⟨b, a, hR⟩ : ∃ b a : ℤ, P %ₘ (X ^ 2 - C (q : ℤ)) = C b * X + C a :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one hdeg⟩
  have hroot : (b : ℝ) * x + a = 0 := by
    have hM0 : aeval x (X ^ 2 - C (q : ℤ)) = 0 := by simp [hx2]
    have h := aeval_modByMonic_eq_self_of_root (p := P) hM0
    rw [hR, hx] at h
    simpa using h
  have hb : b = 0 := by
    by_contra hb
    exact ((irrational_intCast_mul_iff.mpr ⟨hb, hxirr⟩).add_intCast a).ne_zero hroot
  have ha : a = 0 := by simpa [hb] using hroot
  have hdvd : X ^ 2 - C (q : ℤ) ∣ P := by
    rw [← modByMonic_eq_zero_iff_dvd hM, hR, ha, hb]
    simp
  exact (eq_of_monic_of_associated hM hmonic (hMirr.associated_of_dvd hirr hdvd)).symm

/-- A polynomial is an irreducible Weil `q`-polynomial with a real root if and only if either `q`
is not a square and it is `X ^ 2 - q`, or `q = s ^ 2` and it is `X - s` or `X + s`. This is the
classification `irreducible_real_root`. -/
theorem isWeilPolynomial_irreducible_real_root_iff {q : ℕ} {P : ℤ[X]} :
    IsWeilPolynomial q P ∧ Irreducible P ∧ (∃ x : ℝ, aeval x P = 0) ↔
      (¬IsSquare q ∧ P = X ^ 2 - C (q : ℤ)) ∨
        ∃ s : ℕ, q = s ^ 2 ∧ (P = X - C (s : ℤ) ∨ P = X + C (s : ℤ)) := by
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
      have heval : P.IsRoot r := by
        have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) r P
        rw [eq_intCast, hx] at h
        simpa using h.symm
      have hPr : X - C r = P := eq_of_monic_of_associated (monic_X_sub_C r) hP.monic
        ((irreducible_X_sub_C r).associated_of_dvd hirr (dvd_iff_isRoot.mpr heval))
      refine .inr ⟨s, hs, ?_⟩
      rcases hr with rfl | rfl
      · exact .inl hPr.symm
      · exact .inr (by rw [← hPr, map_neg, sub_neg_eq_add])
    · have hx2 : x ^ 2 = q := by
        rcases hx' with h | h <;> simp [h]
      exact .inl ⟨hq, eq_X_sq_sub_C_of_irreducible_of_aeval_eq_zero hq hP.monic hirr hx2 hx⟩
  · rintro (⟨hq, rfl⟩ | ⟨s, rfl, rfl | rfl⟩)
    · exact ⟨isWeilPolynomial_X_sq_sub_C q, irreducible_X_sq_sub_C_natCast hq,
        Real.sqrt q, by simp⟩
    · exact ⟨isWeilPolynomial_X_sub_C_iff.mpr (by simp), irreducible_X_sub_C _, s, by simp⟩
    · rw [← sub_neg_eq_add, ← map_neg]
      exact ⟨isWeilPolynomial_X_sub_C_iff.mpr (by simp), irreducible_X_sub_C _, -s, by simp⟩

/-- An irreducible Weil `0`-polynomial is `X`. -/
theorem IsWeilPolynomial.eq_X_of_irreducible {P : ℤ[X]} (hP : IsWeilPolynomial 0 P)
    (hirr : Irreducible P) : P = X := by
  obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.mp hP
  obtain rfl : n = 1 := by_contra fun hn ↦ not_irreducible_pow hn hirr
  exact pow_one X

end TauCeti
