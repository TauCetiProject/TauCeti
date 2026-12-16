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
coefficient vanishes automatically.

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

/-- At a positive reflection bound, truncation has degree strictly below half that bound,
including when the remainder is zero. -/
theorem two_mul_natDegree_modByMonic_X_pow_half_lt (f : R[X]) {d : ℕ} (hd : 0 < d) :
    2 * (f %ₘ X ^ ((d + 1) / 2)).natDegree < d := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [natDegree_of_subsingleton]
    omega
  have hn : (X ^ ((d + 1) / 2) : R[X]) ≠ 1 := by
    intro h
    have hdeg := congrArg natDegree h
    simp only [natDegree_X_pow, natDegree_one] at hdeg
    omega
  have hdeg := natDegree_modByMonic_lt f (monic_X_pow _) hn
  rw [natDegree_X_pow] at hdeg
  omega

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
    have hc := congrArg (fun p : R[X] => p.coeff k) hanti
    rw [coeff_reflect, revAt_le hkd, coeff_neg] at hc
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
to vanish, so the negative lower-half truncation solves the full reciprocal equation. -/
theorem reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree [IsAddTorsionFree R]
    {f : R[X]} {d : ℕ} (hf : f.natDegree ≤ d) (hanti : f.reflect d = -f) :
    (- (f %ₘ X ^ ((d + 1) / 2))).reflect d -
      (- (f %ₘ X ^ ((d + 1) / 2))) = f := by
  apply reflect_neg_modByMonic_X_pow_half_sub hf hanti
  intro k hk
  have hc := congrArg (fun p : R[X] => p.coeff k) hanti
  have hdk : d - k = k := by omega
  rw [coeff_reflect, revAt_le (by omega), coeff_neg, hdk] at hc
  have hz : 2 • f.coeff k = 0 := by simpa only [two_nsmul] using eq_neg_iff_add_eq_zero.mp hc
  exact (nsmul_eq_zero_iff_right (by decide : 2 ≠ 0)).mp hz

/-- Every anti-reciprocal polynomial of degree at most a positive bound has a unique
reciprocal primitive below half the bound, over an additively torsion-free ring. The witness
is given explicitly by negative truncation. -/
theorem existsUnique_reflect_sub_self [IsAddTorsionFree R] {f : R[X]} {d : ℕ}
    (hd : 0 < d) (hf : f.natDegree ≤ d) (hanti : f.reflect d = -f) :
    ∃! p : R[X], 2 * p.natDegree < d ∧ p.reflect d - p = f := by
  refine ⟨-(f %ₘ X ^ ((d + 1) / 2)), ⟨?_,
    reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree hf hanti⟩, ?_⟩
  · simpa only [natDegree_neg] using two_mul_natDegree_modByMonic_X_pow_half_lt f hd
  · intro p hp
    apply eq_of_reflect_sub_self_eq hp.1
      (by simpa only [natDegree_neg] using two_mul_natDegree_modByMonic_X_pow_half_lt f hd)
    rw [hp.2, reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree hf hanti]

end Polynomial
