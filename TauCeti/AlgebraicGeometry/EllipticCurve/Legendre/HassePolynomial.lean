/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Legendre Hasse polynomial

The polynomial `Hₘ(T) = ∑ᵢ (m.choose i)² Tⁱ` computes, up to the sign `(-1)^m`, the
coefficient of `X^(2*m)` in `(X * (X - 1) * (X - T))^m`. For an odd prime `p` and
`m = (p - 1) / 2`, this is the coefficient used in the Hasse criterion for the Legendre
curve `y² = x(x - 1)(x - T)`.

We prove the coefficient formula over any commutative ring. For an odd prime `p` and
`m = (p - 1) / 2`, the polynomial has degree `m`, takes nonzero values at `0` and `1`
in characteristic `p`, and has a root over an algebraically closed field of characteristic `p`.
Thus its roots are admissible Legendre parameters.
These results concern the polynomial; they do not identify its roots with supersingular curves.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, V.4.1, for the Legendre Hasse polynomial.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- The binomial-square polynomial used for the Legendre Hasse invariant. In odd
characteristic `p`, take `m = (p - 1) / 2`. -/
noncomputable def legendreHassePolynomial (R : Type*) [CommSemiring R] (m : ℕ) : R[X] :=
  ∑ i ∈ range (m + 1), monomial i ((m.choose i : R) ^ 2)

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- At exponent zero the Hasse polynomial is the constant one. -/
@[simp]
theorem legendreHassePolynomial_zero : legendreHassePolynomial R 0 = 1 := by
  simp [legendreHassePolynomial]

/-- Every coefficient is the square of the corresponding binomial coefficient,
including the vanishing coefficients above degree `m`. -/
@[simp]
theorem coeff_legendreHassePolynomial (m i : ℕ) :
    (legendreHassePolynomial R m).coeff i = (m.choose i : R) ^ 2 := by
  classical
  by_cases hi : i < m + 1
  · simp [legendreHassePolynomial, coeff_monomial, Finsupp.single_apply, hi]
  · have hm : m < i := by omega
    simp [legendreHassePolynomial, coeff_monomial, Finsupp.single_apply, hi,
      Nat.choose_eq_zero_of_lt hm]

/-- The Hasse polynomial is compatible with every homomorphism of coefficient rings. -/
@[simp]
theorem map_legendreHassePolynomial (f : R →+* S) (m : ℕ) :
    (legendreHassePolynomial R m).map f = legendreHassePolynomial S m := by
  ext i
  simp

/-- Evaluation of the Hasse polynomial as a binomial-square sum. -/
theorem eval_legendreHassePolynomial (m : ℕ) (t : R) :
    (legendreHassePolynomial R m).eval t =
      ∑ i ∈ range (m + 1), (m.choose i : R) ^ 2 * t ^ i := by
  simp [legendreHassePolynomial, eval_finsetSum]

/-- The constant coefficient of the Hasse polynomial is one. -/
@[simp]
theorem eval_zero_legendreHassePolynomial (m : ℕ) :
    (legendreHassePolynomial R m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_legendreHassePolynomial]
  simp

/-- The value at one is the central binomial coefficient `(2 * m).choose m`. -/
@[simp]
theorem eval_one_legendreHassePolynomial (m : ℕ) :
    (legendreHassePolynomial R m).eval 1 = ((2 * m).choose m : R) := by
  rw [eval_legendreHassePolynomial]
  simp only [one_pow, mul_one]
  simpa only [Nat.cast_sum, Nat.cast_pow] using
    congrArg (fun n : ℕ ↦ (n : R)) (Nat.sum_range_choose_sq m)

/-- No coefficient above degree `m` is nonzero. -/
theorem natDegree_legendreHassePolynomial_le (m : ℕ) :
    (legendreHassePolynomial R m).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [Nat.choose_eq_zero_of_lt hi]

variable [Nontrivial R]

/-- The Hasse polynomial has degree exactly `m`, in every characteristic. -/
@[simp]
theorem natDegree_legendreHassePolynomial (m : ℕ) :
    (legendreHassePolynomial R m).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_legendreHassePolynomial_le m)
  simp

omit [Nontrivial R] in
/-- The Hasse polynomial is monic, including over the zero ring. -/
theorem monic_legendreHassePolynomial (m : ℕ) :
    (legendreHassePolynomial R m).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (natDegree_legendreHassePolynomial_le m) (by simp)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The coefficient of `X^(2*m)` in `(X * (X - 1) * (X - C t))^m` is `(-1)^m` times
the Hasse polynomial evaluated at `t`. For an odd prime `p` and `m = (p - 1) / 2`,
this is the coefficient of `X^(p - 1)` used in the Hasse criterion. -/
theorem coeff_legendre_cubic_pow (m : ℕ) (t : R) :
    ((X * (X - 1) * (X - C t) : R[X]) ^ m).coeff (2 * m) =
      (-1 : R) ^ m * (legendreHassePolynomial R m).eval t := by
  rw [mul_pow, mul_pow, mul_assoc, two_mul, coeff_X_pow_mul]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    eval_legendreHassePolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := by simpa using hi
  -- Expand both binomials; the signs together have total exponent `m`.
  simp only [← C_1, sub_eq_add_neg, ← map_neg C, coeff_X_add_C_pow,
    Nat.sub_sub_self him, Nat.choose_symm him]
  rw [neg_pow]
  have hsign : (-1 : R) ^ (m - i) * (-1) ^ i = (-1) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel him]
  calc
    _ = ((-1 : R) ^ (m - i) * (-1) ^ i) * ((m.choose i : R) ^ 2 * t ^ i) := by ring
    _ = _ := by rw [hsign]

end CommRing

section PrimeCharacteristic

variable {R : Type*} [CommSemiring R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- At the Hasse exponent in prime characteristic, the value at one is nonzero. -/
theorem eval_one_legendreHassePolynomial_ne_zero :
    (legendreHassePolynomial R ((p - 1) / 2)).eval 1 ≠ 0 := by
  rw [eval_one_legendreHassePolynomial]
  apply (CharP.cast_eq_zero_iff R p _).not.mpr
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mp
  exact (Fact.out : p.Prime).coprime_choose_of_lt
    (by have := (Fact.out : p.Prime).two_le; omega) (by omega)

/-- A zero of the Legendre Hasse polynomial in prime characteristic is an admissible
Legendre parameter. -/
theorem ne_zero_and_ne_one_of_eval_legendreHassePolynomial_eq_zero
    {t : R} (ht : (legendreHassePolynomial R ((p - 1) / 2)).eval t = 0) :
    t ≠ 0 ∧ t ≠ 1 := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  constructor
  · rintro rfl
    simp at ht
  · rintro rfl
    exact eval_one_legendreHassePolynomial_ne_zero ht

variable {K : Type*} [Field K] [CharP K p]

/-- Over an algebraically closed field of odd prime characteristic, the Legendre Hasse
polynomial has a root away from the singular parameters `0` and `1`. -/
theorem exists_root_legendreHassePolynomial_ne_zero_ne_one [IsAlgClosed K] (hp : p ≠ 2) :
    ∃ t : K, (legendreHassePolynomial K ((p - 1) / 2)).eval t = 0 ∧ t ≠ 0 ∧ t ≠ 1 := by
  have hm : 0 < (p - 1) / 2 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hdegree : (legendreHassePolynomial K ((p - 1) / 2)).degree ≠ 0 := by
    rw [degree_eq_natDegree (monic_legendreHassePolynomial _).ne_zero,
      natDegree_legendreHassePolynomial]
    exact_mod_cast hm.ne'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdegree
  exact ⟨t, ht, ne_zero_and_ne_one_of_eval_legendreHassePolynomial_eq_zero ht⟩

end PrimeCharacteristic

end TauCeti
