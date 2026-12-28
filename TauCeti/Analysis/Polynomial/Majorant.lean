/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Sum

/-!
# Coefficientwise majorants of polynomials

A real polynomial `P` is a *majorant* of a polynomial `p` over a seminormed ring when
`‖p.coeff i‖ ≤ P.coeff i` for every `i`. Majorants are compatible with multiplication: if `P`
majorizes `p` and `Q` majorizes `q`, then `P * Q` majorizes `p * q`, and `P ^ l` majorizes `p ^ l`.
Since `P` has nonnegative coefficients, its coefficients are computed without cancellation, so a
majorant built from simple factors gives explicit bounds for the coefficients of a product, for
instance of the Taylor coefficients of a product of linear factors.

For a product `p (a X) q (b X)` of dilated polynomials, Cauchy–Schwarz against the binomial weights
of `(‖a‖ ^ 2 + ‖b‖ ^ 2) ^ n` bounds the squared norm of the `n`-th coefficient by the squared norms
of the coefficients of `p` and `q`.

## Main results

* `Polynomial.norm_coeff_mul_le_coeff_mul`: majorants of the factors multiply to a majorant of
  the product.
* `Polynomial.norm_coeff_pow_le_coeff_pow`: the `l`-th power of a majorant is a majorant of the
  `l`-th power.
* `Polynomial.norm_sq_coeff_comp_mul_comp_le`: the quadratic bound for the coefficients of a
  product of dilated polynomials.
-/

public section

namespace Polynomial

variable {R : Type*} [SeminormedRing R]

/-- If `P` and `Q` majorize `p` and `q` coefficientwise, then `P * Q` majorizes `p * q`. -/
theorem norm_coeff_mul_le_coeff_mul {p q : R[X]} {P Q : ℝ[X]}
    (hp : ∀ i, ‖p.coeff i‖ ≤ P.coeff i) (hq : ∀ i, ‖q.coeff i‖ ≤ Q.coeff i) (n : ℕ) :
    ‖(p * q).coeff n‖ ≤ (P * Q).coeff n := by
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hp _) (hq _) (norm_nonneg _) ((norm_nonneg _).trans (hp _)))

/-- If `P` majorizes `p` coefficientwise, then `P ^ l` majorizes `p ^ l`. -/
theorem norm_coeff_pow_le_coeff_pow [NormOneClass R] {p : R[X]} {P : ℝ[X]}
    (hp : ∀ i, ‖p.coeff i‖ ≤ P.coeff i) (l n : ℕ) :
    ‖(p ^ l).coeff n‖ ≤ (P ^ l).coeff n := by
  induction l generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one, coeff_one]
    split_ifs <;> simp
  | succ l ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le_coeff_mul ih hp n

/-- The squared norm of the `n`-th coefficient of `p (a X) q (b X)` is at most
`(‖a‖ ^ 2 + ‖b‖ ^ 2) ^ n` times the sum of `‖p.coeff i‖ ^ 2 * ‖q.coeff j‖ ^ 2` over `i + j = n`. -/
theorem norm_sq_coeff_comp_mul_comp_le (p q : R[X]) (a b : R) (n : ℕ) :
    ‖(p.comp (C a * X) * q.comp (C b * X)).coeff n‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ n *
        ∑ x ∈ Finset.antidiagonal n, ‖p.coeff x.1‖ ^ 2 * ‖q.coeff x.2‖ ^ 2 := by
  have hcoeff (r : R[X]) (c : R) (i : ℕ) :
      ‖(r.comp (C c * X)).coeff i‖ ≤ ‖c‖ ^ i * ‖r.coeff i‖ := by
    rw [comp_C_mul_X_coeff, mul_comm (‖c‖ ^ i)]
    rcases i.eq_zero_or_pos with rfl | hi
    · simp
    · exact norm_mul_le_of_le le_rfl (norm_pow_le' c hi)
  have hbinom : ∑ x ∈ Finset.antidiagonal n, (‖a‖ ^ x.1 * ‖b‖ ^ x.2) ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ n := by
    rw [(Commute.all _ _).add_pow']
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hchoose : (1 : ℝ) ≤ n.choose x.1 := by
      exact_mod_cast Nat.choose_pos (by have := Finset.mem_antidiagonal.1 hx; omega)
    rw [nsmul_eq_mul, mul_pow, pow_right_comm _ x.1 2, pow_right_comm _ x.2 2]
    exact le_mul_of_one_le_left (by positivity) hchoose
  calc ‖(p.comp (C a * X) * q.comp (C b * X)).coeff n‖ ^ 2
      ≤ (∑ x ∈ Finset.antidiagonal n,
          (‖a‖ ^ x.1 * ‖b‖ ^ x.2) * (‖p.coeff x.1‖ * ‖q.coeff x.2‖)) ^ 2 := by
        gcongr
        rw [coeff_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        exact (norm_mul_le_of_le (hcoeff p a x.1) (hcoeff q b x.2)).trans_eq
          (mul_mul_mul_comm _ _ _ _)
    _ ≤ (∑ x ∈ Finset.antidiagonal n, (‖a‖ ^ x.1 * ‖b‖ ^ x.2) ^ 2) *
          ∑ x ∈ Finset.antidiagonal n, (‖p.coeff x.1‖ * ‖q.coeff x.2‖) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
        simp only [mul_pow (‖p.coeff _‖)]
        exact mul_le_mul_of_nonneg_right hbinom (Finset.sum_nonneg fun _ _ ↦ by positivity)

end Polynomial
