/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Identities
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.RingDivision

/-!
# Roots of polynomials modulo powers of `X`

Let `r` be a natural number that is a unit in a commutative ring. A polynomial `u` with
`u(0) = 1` has, for every `n`, exactly one `r`-th root modulo `X ^ n` with constant coefficient `1`.
Uniqueness holds because in `p ^ r - q ^ r = (∑ pⁱ q^(r - 1 - i)) (p - q)` the constant coefficient
of the sum is a unit. Existence is effective: Newton iteration computes the root one coefficient
at a time.

## Main definitions

* `Polynomial.powRootApprox u r j`: the Newton approximation of the `r`-th root of `u`, correct
  modulo `X ^ (j + 1)`.

## Main results

* `Polynomial.X_pow_dvd_pow_sub_pow_iff`: the uniqueness of `r`-th roots modulo `X ^ n`.
* `Polynomial.X_pow_dvd_powRootApprox_pow_sub`: the `r`-th power of the approximation agrees with
  `u` modulo `X ^ (j + 1)`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Exercise 20.3 and Algorithm 20.4, pp. 581–582.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/PowerSeriesRoot.lean`, is a prior formalization of the Newton approximation
  and its correctness. The proofs here are independent of it.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {r : ℕ}

/-- **Uniqueness of `r`-th roots modulo `X ^ n`**, for `r` a unit: two polynomials with the same
constant coefficient, a unit, have congruent `r`-th powers modulo `X ^ n` exactly when they are
congruent. -/
theorem X_pow_dvd_pow_sub_pow_iff (hr : IsUnit (r : R)) {p q : R[X]} (hp : IsUnit (p.coeff 0))
    (hpq : p.coeff 0 = q.coeff 0) {n : ℕ} : X ^ n ∣ p ^ r - q ^ r ↔ X ^ n ∣ p - q := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.trans (sub_dvd_pow_sub_pow p q r)⟩
  rw [← geom_sum₂_mul] at H
  have hunit : IsUnit ((∑ i ∈ Finset.range r, p ^ i * q ^ (r - 1 - i)).eval 0) := by
    simp only [eval_finsetSum, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero, ← hpq,
      geom_sum₂_self]
    exact hr.mul (hp.pow _)
  have hcop : IsCoprime X (∑ i ∈ Finset.range r, p ^ i * q ^ (r - 1 - i)) := by
    simpa only [map_zero, sub_zero] using (isCoprime_X_sub_C_iff_isUnit_eval _ (a := 0)).2 hunit
  exact hcop.pow_left.dvd_of_dvd_mul_left H

/-- The **Newton approximation of the `r`-th root** of `u`, computed one coefficient at a time from
the constant polynomial `1`. When `u(0) = 1` and `r` is a unit, it is an `r`-th root of `u` modulo
`X ^ (j + 1)`; see `Polynomial.X_pow_dvd_powRootApprox_pow_sub`. -/
noncomputable def powRootApprox (u : R[X]) (r : ℕ) : ℕ → R[X]
  | 0 => 1
  | j + 1 =>
    powRootApprox u r j + C (Ring.inverse (r : R) *
      (u.coeff (j + 1) - (powRootApprox u r j ^ r).coeff (j + 1))) * X ^ (j + 1)

@[simp]
theorem powRootApprox_zero (u : R[X]) (r : ℕ) : powRootApprox u r 0 = 1 := by
  rw [powRootApprox]

theorem powRootApprox_succ (u : R[X]) (r j : ℕ) :
    powRootApprox u r (j + 1) = powRootApprox u r j + C (Ring.inverse (r : R) *
      (u.coeff (j + 1) - (powRootApprox u r j ^ r).coeff (j + 1))) * X ^ (j + 1) := by
  rw [powRootApprox]

/-- The `j`-th Newton approximation has degree at most `j`. -/
theorem natDegree_powRootApprox_le (u : R[X]) (r j : ℕ) : (powRootApprox u r j).natDegree ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [powRootApprox_succ]
    exact natDegree_add_le_of_degree_le (ih.trans j.le_succ) (natDegree_C_mul_X_pow_le _ _)

/-- The Newton approximations have constant coefficient `1`. -/
@[simp]
theorem coeff_zero_powRootApprox (u : R[X]) (r j : ℕ) : (powRootApprox u r j).coeff 0 = 1 := by
  induction j with
  | zero => simp
  | succ j ih => simp [powRootApprox_succ, ih, coeff_X_pow]

/-- **Newton iteration for `r`-th roots**: if `r` is a unit and `u(0) = 1`, the `r`-th power of the
`j`-th approximation is congruent to `u` modulo `X ^ (j + 1)`. -/
theorem X_pow_dvd_powRootApprox_pow_sub (hr : IsUnit (r : R)) {u : R[X]} (hu : u.coeff 0 = 1)
    (j : ℕ) : X ^ (j + 1) ∣ powRootApprox u r j ^ r - u := by
  induction j with
  | zero => simp [X_dvd_iff, hu]
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    set p := powRootApprox u r j with hp
    -- The error at step `j` is `X ^ (j + 1) * e`, and `c` is chosen to cancel `e(0)`.
    set c := Ring.inverse (r : R) * (u.coeff (j + 1) - (p ^ r).coeff (j + 1)) with hc
    have he0 : e.coeff 0 = (p ^ r).coeff (j + 1) - u.coeff (j + 1) := by
      rw [← coeff_sub, he, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    have hrc : (r : R) * c = -e.coeff 0 := by
      rw [hc, ← mul_assoc, Ring.mul_inverse_cancel _ hr, he0]
      ring
    obtain ⟨k, hk⟩ := add_pow_expansion p (C c * X ^ (j + 1)) r
    have hfactor : powRootApprox u r (j + 1) ^ r - u =
        X ^ (j + 1) * (e + (r : R[X]) * p ^ (r - 1) * C c + k * C c ^ 2 * X ^ (j + 1)) := by
      rw [powRootApprox_succ, ← hp, ← hc, hk]
      linear_combination he
    rw [hfactor, pow_succ X (j + 1)]
    refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
    have hp0 : (p ^ (r - 1)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hp,
        coeff_zero_powRootApprox, one_pow]
    simp [mul_coeff_zero, hp0, hrc, coeff_X_pow]

end Polynomial
