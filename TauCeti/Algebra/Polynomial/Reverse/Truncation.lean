/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Reverse
public import TauCeti.Algebra.Polynomial.Div
import Mathlib.Algebra.Group.Torsion

/-!
# Solving a bounded reciprocal difference by truncation

The equation `reflect d p - p = f`, with `p` supported strictly below `d / 2`,
has at most one solution. Its candidate is the negative of the remainder of `f` modulo
`X ^ ((d + 1) / 2)`. If `f` is anti-reciprocal, has degree at most `d`, and has zero
middle coefficient, this candidate satisfies the equation in every degree, including
those above the truncation bound. Over an additively torsion-free ring the middle
coefficient and all coefficients above `d` vanish automatically.

Truncation modulo `X ^ (j + n)` commutes with multiplication by `X ^ j`
(`Polynomial.X_pow_mul_modByMonic_X_pow_add`), so a power of `X` can be pulled out of a
truncation below half the reflection bound.

This is the polynomial step in the truncation construction of Kazhdan–Lusztig
polynomials: after establishing anti-reciprocity of the triangular interval sum,
the full reciprocal identity follows, rather than only its lower coefficients.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
Theorem 5.1.4, proof by truncation.
-/

public section

namespace Polynomial

variable {R : Type*} [Ring R]

/-- Truncation modulo `X ^ ((d + 1) / 2)` keeps exactly the coefficients strictly below
half the reflection bound. -/
theorem coeff_modByMonic_X_pow_half (f : R[X]) (d k : ℕ) :
    (f %ₘ X ^ ((d + 1) / 2)).coeff k = if 2 * k < d then f.coeff k else 0 := by
  split_ifs with hk
  · exact coeff_modByMonic_X_pow f (by omega)
  · exact coeff_modByMonic_X_pow_of_le f (by omega)

/-- Multiplying by `X ^ j` and raising the truncation bound by `j` commutes with truncation. -/
theorem X_pow_mul_modByMonic_X_pow_add (f : R[X]) (j n : ℕ) :
    (X ^ j * f) %ₘ X ^ (j + n) = X ^ j * (f %ₘ X ^ n) := by
  ext k
  rw [coeff_X_pow_mul']
  by_cases hk : k < j + n
  · rw [coeff_modByMonic_X_pow _ hk, coeff_X_pow_mul']
    split_ifs with hjk
    · rw [coeff_modByMonic_X_pow _ (by omega)]
    · rfl
  · rw [coeff_modByMonic_X_pow_of_le _ (by omega), ite_eq_left (by omega),
      coeff_modByMonic_X_pow_of_le _ (by omega)]

/-- Multiplying by `X ^ j` and raising the reflection bound by `2 * j` commutes with truncation
below half the bound. -/
theorem X_pow_mul_modByMonic_X_pow_half (f : R[X]) (j d : ℕ) :
    (X ^ j * f) %ₘ X ^ ((2 * j + d + 1) / 2) = X ^ j * (f %ₘ X ^ ((d + 1) / 2)) := by
  rw [show (2 * j + d + 1) / 2 = j + (d + 1) / 2 by omega, X_pow_mul_modByMonic_X_pow_add]

/-- If the coefficient `c` vanishes unless `n ≤ d` and `n` has the parity of `d`, then the factor
`c • X ^ ((d - n) / 2)` can be pulled out of the truncation below half of `d`, leaving the
truncation below half of `n`. -/
theorem smul_X_pow_mul_modByMonic_X_pow_half {c : R} {d n : ℕ}
    (h : c ≠ 0 → n ≤ d ∧ n % 2 = d % 2) (f : R[X]) :
    (c • (X ^ ((d - n) / 2) * f)) %ₘ X ^ ((d + 1) / 2) =
      c • (X ^ ((d - n) / 2) * (f %ₘ X ^ ((n + 1) / 2))) := by
  by_cases hc : c = 0
  · simp [hc]
  have hd := h hc
  rw [show (d + 1) / 2 = (d - n) / 2 + (n + 1) / 2 by omega, ← X_pow_mul_modByMonic_X_pow_add]
  ext k
  by_cases hk : k < (d - n) / 2 + (n + 1) / 2
  · simp [coeff_modByMonic_X_pow _ hk]
  · simp [coeff_modByMonic_X_pow_of_le _ (not_lt.1 hk)]

/-- At a positive reflection bound, truncation has degree strictly below half that bound,
including when the remainder is zero. -/
theorem two_mul_natDegree_modByMonic_X_pow_half_lt (f : R[X]) {d : ℕ} (hd : 0 < d) :
    2 * (f %ₘ X ^ ((d + 1) / 2)).natDegree < d := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [natDegree_of_subsingleton]
    omega
  have hn : (X ^ ((d + 1) / 2) : R[X]) ≠ 1 := by
    simpa only [C_0, add_zero] using
      X_pow_add_C_ne_one (n := (d + 1) / 2) (by omega) (0 : R)
  have hdeg := natDegree_modByMonic_lt f (monic_X_pow _) hn
  rw [natDegree_X_pow] at hdeg
  omega

/-- Below half the reflection bound, a polynomial is recovered by truncating the difference
between it and its bounded reciprocal. -/
theorem sub_reflect_modByMonic_X_pow_half {p : R[X]} {d : ℕ} (hp : 2 * p.natDegree < d) :
    (p - p.reflect d) %ₘ X ^ ((d + 1) / 2) = p := by
  ext k
  rw [coeff_modByMonic_X_pow_half]
  split_ifs with hk
  · rw [← neg_sub, coeff_neg, coeff_reflect_sub_self_of_two_mul_lt hp hk, neg_neg]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- An anti-reciprocal polynomial with zero middle coefficient is the reciprocal difference
of its negative lower-half truncation. The degree bound ensures there are no terms beyond
the interval on which reflection reverses exponents. -/
theorem reflect_neg_modByMonic_X_pow_half_sub {f : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) (hanti : f.reflect d = -f)
    (hmid : ∀ k, 2 * k = d → f.coeff k = 0) :
    (- (f %ₘ X ^ ((d + 1) / 2))).reflect d -
      (- (f %ₘ X ^ ((d + 1) / 2))) = f := by
  ext k
  rw [coeff_sub, coeff_reflect, coeff_neg, coeff_neg,
    coeff_modByMonic_X_pow_half, coeff_modByMonic_X_pow_half]
  by_cases hkd : k ≤ d
  · rw [revAt_le hkd]
    have hc := coeff_revAt_of_reflect_eq_neg hanti k
    rw [revAt_le hkd] at hc
    rcases lt_trichotomy (2 * k) d with hk | hk | hk
    · rw [ite_eq_right (by omega), ite_eq_left hk]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hmid k hk]
      simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), hc]
      simp
  · rw [revAt_eq_self_of_lt (by omega), ite_eq_right (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

/-- Over an additively torsion-free ring, anti-reciprocity forces the middle coefficient
and all coefficients above the reflection bound to vanish, so the negative lower-half
truncation solves the full reciprocal equation. -/
theorem reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree [IsAddTorsionFree R]
    {f : R[X]} {d : ℕ} (hanti : f.reflect d = -f) :
    (- (f %ₘ X ^ ((d + 1) / 2))).reflect d -
      (- (f %ₘ X ^ ((d + 1) / 2))) = f := by
  have hf : f.natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hc := coeff_revAt_of_reflect_eq_neg hanti k
    rw [revAt_eq_self_of_lt hk] at hc
    exact self_eq_neg.mp hc
  apply reflect_neg_modByMonic_X_pow_half_sub hf hanti
  intro k hk
  have hc := coeff_revAt_of_reflect_eq_neg hanti k
  have hdk : d - k = k := by omega
  rw [revAt_le (by omega), hdk] at hc
  exact self_eq_neg.mp hc

/-- Every polynomial anti-reciprocal at a positive bound has a unique
reciprocal primitive below half the bound, over an additively torsion-free ring. The witness
is given explicitly by negative truncation. -/
theorem existsUnique_reflect_sub_self [IsAddTorsionFree R] {f : R[X]} {d : ℕ}
    (hd : 0 < d) (hanti : f.reflect d = -f) :
    ∃! p : R[X], 2 * p.natDegree < d ∧ p.reflect d - p = f := by
  refine existsUnique_of_exists_of_unique ?_ fun p q hp hq =>
    eq_of_reflect_sub_self_eq hp.1 hq.1 (hp.2.trans hq.2.symm)
  refine ⟨-(f %ₘ X ^ ((d + 1) / 2)), ?_,
    reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree hanti⟩
  simpa only [natDegree_neg] using two_mul_natDegree_modByMonic_X_pow_half_lt f hd

end Polynomial
