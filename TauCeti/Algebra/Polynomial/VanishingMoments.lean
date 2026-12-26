/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

/-!
# Vanishing moments and divisibility by powers of `X - 1`

The moments of a polynomial `p = ∑ aⱼ Xʲ` are the sums `∑ aⱼ j ^ q`. The moment of order `q` is the
value at `1` of `(X d/dX) ^ q p`, so the moments of order less than `n` vanish if `(X - 1) ^ n`
divides `p`. In characteristic zero the converse holds, as the Taylor coefficients of `p` at `1` are
the sums `∑ aⱼ (j.choose d)`, and `d! (j.choose d)` is a polynomial in `j` of degree `d`.

## Main results

* `Polynomial.sum_coeff_mul_pow_eq_zero_of_X_sub_one_pow_dvd`: if `(X - 1) ^ n` divides `p`, then
  the moments of order less than `n` vanish.
* `Polynomial.X_sub_one_pow_dvd_iff_forall_sum_coeff_mul_pow_eq_zero`: over a field of
  characteristic zero this is an equivalence.
-/

public section

open scoped Nat

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

-- The Euler operator `X d/dX` shifts the moments.
private theorem sum_mul_pow_succ (p : R[X]) (q : ℕ) :
    p.sum (fun j a ↦ a * (j : R) ^ (q + 1)) =
      (X * derivative p).sum fun j a ↦ a * (j : R) ^ q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [sum_add_index _ _ _ (by simp) (by simp [add_mul]), h₁, h₂, derivative_add, mul_add,
      sum_add_index _ _ _ (by simp) (by simp [add_mul])]
  | monomial n a =>
    rcases n with _ | n
    · simp
    · rw [derivative_monomial, Nat.add_sub_cancel, X_mul_monomial,
        sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
      ring

/-- If `(X - 1) ^ n` divides `p`, then the moments of `p` of order less than `n` vanish. -/
theorem sum_coeff_mul_pow_eq_zero_of_X_sub_one_pow_dvd {p : R[X]} {n q : ℕ}
    (h : (X - 1) ^ n ∣ p) (hq : q < n) : p.sum (fun j a ↦ a * (j : R) ^ q) = 0 := by
  induction q generalizing p n with
  | zero =>
    have h₁ : p.eval 1 = 0 := by
      obtain ⟨g, rfl⟩ := (dvd_pow_self (X - 1 : R[X]) hq.ne').trans h
      simp
    simpa [eval_eq_sum] using h₁
  | succ q ih =>
    rw [sum_mul_pow_succ]
    exact ih ((pow_sub_one_dvd_derivative_of_pow_dvd h).mul_left X) (Nat.lt_sub_of_add_lt hq)

end CommRing

/-- **Vanishing moments.** Over a field of characteristic zero, `(X - 1) ^ n` divides `p` if and
only if the moments of `p` of order less than `n` vanish. -/
theorem X_sub_one_pow_dvd_iff_forall_sum_coeff_mul_pow_eq_zero {K : Type*} [Field K] [CharZero K]
    {p : K[X]} {n : ℕ} :
    (X - 1) ^ n ∣ p ↔ ∀ q < n, p.sum (fun j a ↦ a * (j : K) ^ q) = 0 := by
  refine ⟨fun h q hq ↦ sum_coeff_mul_pow_eq_zero_of_X_sub_one_pow_dvd h hq, fun h ↦ ?_⟩
  rw [← C_1, X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  intro d hd
  -- the sums over `P(j)` vanish for every polynomial `P` of degree less than `n`
  have hP (P : K[X]) (hP : P.natDegree < n) : p.sum (fun j a ↦ a * P.eval (j : K)) = 0 := by
    simp only [eval_eq_sum_range, sum_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have := h q (by have := Finset.mem_range.1 hq; lia)
    rw [sum_def] at this
    rw [← mul_zero (P.coeff q), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdeg : (descPochhammer K d).natDegree < n := by rwa [descPochhammer_natDegree]
  have hsum := hP _ hdeg
  have hcoeff : (taylor 1 p).coeff d = p.sum fun j a ↦ a * ((j.choose d : ℕ) : K) := by
    rw [taylor_coeff, hasseDeriv_apply, eval_sum, sum_def, sum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [hcoeff]
  have hd₀ : (d ! : K) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  refine (mul_eq_zero.1 ?_).resolve_left hd₀
  rw [← hsum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_choose_eq_descPochhammer_div K]
  field_simp

end Polynomial
