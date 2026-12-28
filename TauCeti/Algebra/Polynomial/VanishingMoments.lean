/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Algebra.Polynomial.Derivative.Moments
import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Vanishing moments and divisibility by powers of `X - 1`

The moments of a polynomial `p = ∑ aⱼ Xʲ` are the sums `∑ aⱼ j ^ q`. The moment of order `q` is the
value at `1` of `(X d/dX) ^ q p`, so the moments of order less than `n` vanish if `(X - 1) ^ n`
divides `p`. Over an integral domain of characteristic zero the converse holds, as the Taylor
coefficients of `p` at `1` are the sums `∑ aⱼ (j.choose d)`, and `d! (j.choose d)` is a polynomial
in `j` of degree `d`. The factor `d!` can be cancelled because it is not zero and the ring has no
zero divisors.

## Main results

* `Polynomial.sum_coeff_mul_pow_eq_zero_of_X_sub_one_pow_dvd`: if `(X - 1) ^ n` divides `p`, then
  the moments of order less than `n` vanish.
* `Polynomial.X_sub_one_pow_dvd_iff_forall_sum_coeff_mul_pow_eq_zero`: over an integral
  domain of characteristic zero this is an equivalence.
-/

public section

open scoped Nat

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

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
    rw [← sum_X_mul_derivative_mul_pow]
    exact ih ((pow_sub_one_dvd_derivative_of_pow_dvd h).mul_left X) (Nat.lt_sub_of_add_lt hq)

end CommRing

/-- **Vanishing moments.** Over an integral domain of characteristic zero, `(X - 1) ^ n` divides
`p` if and only if the moments of `p` of order less than `n` vanish. -/
theorem X_sub_one_pow_dvd_iff_forall_sum_coeff_mul_pow_eq_zero {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] {p : R[X]} {n : ℕ} :
    (X - 1) ^ n ∣ p ↔ ∀ q < n, p.sum (fun j a ↦ a * (j : R) ^ q) = 0 := by
  refine ⟨fun h q hq ↦ sum_coeff_mul_pow_eq_zero_of_X_sub_one_pow_dvd h hq, fun h ↦ ?_⟩
  rw [← C_1, X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
  intro d hd
  -- the sums over `P(j)` vanish for every polynomial `P` of degree less than `n`
  have hP (P : R[X]) (hP : P.natDegree < n) : p.sum (fun j a ↦ a * P.eval (j : R)) = 0 := by
    have h' := sum_mul_eval_eq_of_sum_mul_pow_eq (ι := p.support) (κ := Fin 0)
      (c := fun j ↦ p.coeff j) (z := fun j ↦ ((j : ℕ) : R)) (d := 0) (w := 0)
      (fun q hq ↦ by simpa [sum_def, ← Finset.sum_coe_sort p.support] using h q hq) hP
    simpa [sum_def, ← Finset.sum_coe_sort p.support] using h'
  have hdeg : (descPochhammer R d).natDegree < n := by rwa [descPochhammer_natDegree]
  have hsum := hP _ hdeg
  have hcoeff : (hasseDeriv d p).eval 1 = p.sum fun j a ↦ a * ((j.choose d : ℕ) : R) := by
    rw [hasseDeriv_apply, eval_sum, sum_def, sum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [hcoeff]
  have hd₀ : (d ! : R) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  refine (mul_eq_zero.1 ?_).resolve_left hd₀
  rw [← hsum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_left_comm]

end Polynomial
