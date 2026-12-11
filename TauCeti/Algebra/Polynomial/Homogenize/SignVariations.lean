/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.Data.List.SignVariations

/-!
# Sign variations of homogeneous substitutions

For a matrix `M = [[α, β], [γ, δ]]`, the homogeneous substitution `p.homogSubst n M` is the
Möbius transform `(γ X + δ) ^ n p ((α X + β) / (γ X + δ))`. Counting real roots on an interval
reads them off the sign variations of the coefficients of such transforms. This file records
when two transforms have the same number of sign variations:

* the variations of a polynomial depend only on the signs of its coefficients
  (`Polynomial.signVariations_congr`), and a polynomial with nonnegative coefficients has none;
* substituting along a diagonal matrix with positive entries, that is, rescaling both homogeneous
  variables by positive factors, keeps them (`Polynomial.signVariations_homogSubst_diagonal`,
  `Polynomial.signVariations_homogSubst_mul_diagonal`). Over an ordered field this turns the
  transform along `[[a, b], [c, d]]` with `0 < c` and `0 < d` into the transform along
  `[[a / c, b / d], [1, 1]]`, the transform of the interval with ends `b / d` and `a / c`
  (`Polynomial.signVariations_homogSubst_div`). These are the transforms of the convergents of a
  continued fraction in Vincent's theorem;
* a matrix with two equal columns gives a constant multiple of `(X + 1) ^ n`, which has no sign
  variation (`Polynomial.homogSubst_eq_C_mul_X_add_one_pow`,
  `Polynomial.signVariations_homogSubst_eq_zero`).

## References

* M. Mignotte, *Mathematics for Computer Algebra*, Springer, 1992, Theorem 5.6 (Vincent's
  theorem).
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Notation 10.25 and Proposition 10.27 (Descartes' rule on an interval).
-/

public section

open SignType

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The sign variations of a polynomial depend only on the signs of its coefficients. -/
theorem signVariations_congr {S : Type*} [Semiring S] [LinearOrder S] {p : R[X]} {q : S[X]}
    (h : ∀ k, sign (p.coeff k) = sign (q.coeff k)) :
    p.signVariations = q.signVariations := by
  have hz (k : ℕ) : p.coeff k = 0 ↔ q.coeff k = 0 := by
    rw [← sign_eq_zero_iff, h k, sign_eq_zero_iff]
  rcases eq_or_ne p 0 with rfl | hp
  · obtain rfl : q = 0 := by
      ext k
      simpa using (hz k).mp (coeff_zero k)
    rw [signVariations_zero, signVariations_zero]
  have hq : q ≠ 0 := fun hq ↦ hp (by ext k; simpa [hq] using (hz k).mpr)
  have hdeg : p.natDegree = q.natDegree := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hN ↦ (hz _).mpr (coeff_eq_zero_of_natDegree_lt hN))
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hN ↦ (hz _).mp (coeff_eq_zero_of_natDegree_lt hN))
  rw [signVariations, signVariations, coeffList_of_ne_zero hp, coeffList_of_ne_zero hq, hdeg]
  exact List.signVariations_congr (by simp only [List.map_map, Function.comp_def, h])

/-- A polynomial whose coefficients are all nonnegative has no sign variation. -/
theorem signVariations_eq_zero_of_forall_coeff_nonneg {p : R[X]} (h : ∀ k, 0 ≤ p.coeff k) :
    p.signVariations = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact signVariations_zero R
  rw [signVariations, coeffList_of_ne_zero hp]
  exact List.signVariations_eq_zero_of_forall_nonneg fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact h k

end Semiring

section CommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Substituting along a diagonal matrix with positive entries keeps the sign variations of a
polynomial of degree at most the formal degree. -/
theorem signVariations_homogSubst_diagonal {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) {c d : R}
    (hc : 0 < c) (hd : 0 < d) :
    (p.homogSubst n !![c, 0; 0, d]).signVariations = p.signVariations := by
  refine signVariations_congr fun k ↦ ?_
  rw [coeff_homogSubst_diagonal]
  split_ifs with hk
  · simp [sign_mul, sign_pow, sign_pos hc, sign_pos hd]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.mp hk))]

/-- Rescaling the two homogeneous variables by positive factors, that is, multiplying the matrix
on the right by a diagonal matrix with positive entries, keeps the sign variations of a
homogeneous substitution. -/
theorem signVariations_homogSubst_mul_diagonal (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    {c d : R} (hc : 0 < c) (hd : 0 < d) :
    (p.homogSubst n (M * !![c, 0; 0, d])).signVariations = (p.homogSubst n M).signVariations := by
  rw [homogSubst_mul_matrix]
  exact signVariations_homogSubst_diagonal (natDegree_homogSubst_le p n M) hc hd

/-- A homogeneous substitution along a matrix with two equal columns has no sign variation: it
is a constant multiple of `(X + 1) ^ n`. -/
theorem signVariations_homogSubst_eq_zero (p : R[X]) (n : ℕ) (a b : R) :
    (p.homogSubst n !![a, a; b, b]).signVariations = 0 := by
  rw [homogSubst_eq_C_mul_X_add_one_pow]
  rcases eq_or_ne (MvPolynomial.aeval ![a, b] (p.homogenize n)) 0 with h | h
  · rw [h, map_zero, zero_mul, signVariations_zero]
  · rw [signVariations_C_mul _ h]
    exact signVariations_eq_zero_of_forall_coeff_nonneg fun k ↦ by
      rw [coeff_X_add_one_pow]
      exact Nat.cast_nonneg _

end CommRing

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over an ordered field, the substitution along `[[a, b], [c, d]]` with `0 < c` and `0 < d`
has the sign variations of the substitution along `[[a / c, b / d], [1, 1]]`. The first is the
transform `(c X + d) ^ n p ((a X + b) / (c X + d))`; the second is the transform
`(X + 1) ^ n p (((a / c) X + b / d) / (X + 1))` of the interval with ends `b / d` and `a / c`,
and the first is `d ^ n` times the second evaluated at `(c / d) X`. -/
theorem signVariations_homogSubst_div (p : K[X]) (n : ℕ) (a b : K) {c d : K} (hc : 0 < c)
    (hd : 0 < d) :
    (p.homogSubst n !![a / c, b / d; 1, 1]).signVariations =
      (p.homogSubst n !![a, b; c, d]).signVariations := by
  have hM : !![a, b; c, d] = !![a / c, b / d; 1, 1] * !![c, 0; 0, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc.ne', hd.ne']
  rw [hM, signVariations_homogSubst_mul_diagonal _ _ _ hc hd]

end Field

end Polynomial
