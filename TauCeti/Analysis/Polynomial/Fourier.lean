/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Fourier
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Parseval's identity over a range of coefficients, and products of dilated polynomials

Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage` sums the squared norms of the
coefficients over the support of a complex polynomial. This file gives the same identity for a
sum over `range N`, for every `N` above which all coefficients vanish. Comparing coefficients by
Cauchy–Schwarz then bounds the quadratic mean of a product `P (a z) R (b z)` of dilated polynomials
by the product of the quadratic means of `P` and `R` whenever `‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1`.

## Main statements

* `Polynomial.sum_range_sq_norm_coeff_eq_circleAverage`: if `p.coeff i = 0` for every `N ≤ i`,
  then `∑ i < N, ‖p.coeff i‖ ^ 2` is the circle average of `‖p z‖ ^ 2` over the unit circle.
* `Polynomial.circleAverage_norm_sq_eval_mul_eval_le`: the contractive product estimate.
* `Polynomial.circleAverage_norm_eval_mul_pow_le`: the iterated estimate for a single polynomial.
-/

public section

open Finset

namespace Polynomial

/-- Parseval's identity over `range N`: if every coefficient of index at least `N` vanishes, the
sum of `‖p.coeff i‖ ^ 2` over `i < N` is the average of `‖p.eval z‖ ^ 2` over the unit circle. -/
theorem sum_range_sq_norm_coeff_eq_circleAverage (p : ℂ[X]) {N : ℕ}
    (hp : ∀ i, N ≤ i → p.coeff i = 0) :
    ∑ i ∈ range N, ‖p.coeff i‖ ^ 2 = Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  rw [← sum_sq_norm_coeff_eq_circleAverage]
  refine (sum_subset (fun i hi ↦ mem_range.2 ?_) fun i _ hi ↦ ?_).symm
  · by_contra h
    exact mem_support_iff.1 hi (hp i (not_lt.1 h))
  · rw [notMem_support_iff.1 hi, norm_zero, sq, mul_zero]

/-- The coefficients of `P (a z) R (b z)`: Cauchy–Schwarz against the binomial weights
`‖a‖ ^ (2 i) ‖b‖ ^ (2 j)`, whose sum over `i + j = n` is at most `(‖a‖ ^ 2 + ‖b‖ ^ 2) ^ n`. -/
private theorem norm_sq_coeff_mul_comp_le (P R : ℂ[X]) {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1)
    (n : ℕ) :
    ‖(P.comp (.C a * .X) * R.comp (.C b * .X)).coeff n‖ ^ 2 ≤
      ∑ x ∈ antidiagonal n, ‖P.coeff x.1‖ ^ 2 * ‖R.coeff x.2‖ ^ 2 := by
  have hbinom : ∑ x ∈ antidiagonal n, (‖a‖ ^ x.1 * ‖b‖ ^ x.2) ^ 2 ≤ 1 := by
    refine le_trans ?_ (pow_le_one₀ (n := n) (by positivity) hab)
    rw [(Commute.all _ _).add_pow']
    refine sum_le_sum fun x hx ↦ ?_
    have hchoose : (1 : ℝ) ≤ n.choose x.1 := by
      exact_mod_cast Nat.choose_pos (by have := mem_antidiagonal.1 hx; omega)
    rw [nsmul_eq_mul, mul_pow, pow_right_comm _ x.1 2, pow_right_comm _ x.2 2]
    exact le_mul_of_one_le_left (by positivity) hchoose
  calc ‖(P.comp (.C a * .X) * R.comp (.C b * .X)).coeff n‖ ^ 2
      ≤ (∑ x ∈ antidiagonal n,
          (‖a‖ ^ x.1 * ‖b‖ ^ x.2) * (‖P.coeff x.1‖ * ‖R.coeff x.2‖)) ^ 2 := by
        gcongr
        rw [coeff_mul]
        refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ ↦ ?_)
        rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
        simp only [norm_mul, norm_pow]
        ring
    _ ≤ (∑ x ∈ antidiagonal n, (‖a‖ ^ x.1 * ‖b‖ ^ x.2) ^ 2) *
          ∑ x ∈ antidiagonal n, (‖P.coeff x.1‖ * ‖R.coeff x.2‖) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
        simp only [mul_pow (‖P.coeff _‖)]
        exact mul_le_of_le_one_left (by positivity) hbinom

/-- **Contractive products of dilated polynomials.** If `‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1`, then the mean of
`‖P (a z) R (b z)‖ ^ 2` over the unit circle is at most the product of the means of
`‖P z‖ ^ 2` and `‖R z‖ ^ 2`. -/
theorem circleAverage_norm_sq_eval_mul_eval_le (P R : ℂ[X]) {a b : ℂ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1) :
    Real.circleAverage (fun z ↦ ‖P.eval (a * z) * R.eval (b * z)‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 *
        Real.circleAverage (fun z ↦ ‖R.eval z‖ ^ 2) 0 1 := by
  set S := P.comp (.C a * .X) * R.comp (.C b * .X)
  have hS : (fun z ↦ ‖P.eval (a * z) * R.eval (b * z)‖ ^ 2) = fun z ↦ ‖S.eval z‖ ^ 2 := by
    ext z
    simp [S]
  set N := max (max P.natDegree R.natDegree) S.natDegree + 1
  have hN (T : ℂ[X]) (hT : T.natDegree < N) (i : ℕ) (hi : N ≤ i) : T.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (hT.trans_le hi)
  rw [hS, ← S.sum_range_sq_norm_coeff_eq_circleAverage (hN S (by grind)),
    ← P.sum_range_sq_norm_coeff_eq_circleAverage (hN P (by grind)),
    ← R.sum_range_sq_norm_coeff_eq_circleAverage (hN R (by grind)), sum_mul_sum]
  refine (sum_le_sum fun n _ ↦ norm_sq_coeff_mul_comp_le P R hab n).trans ?_
  rw [Finset.Nat.sum_range_sum_antidiagonal fun i j ↦ ‖P.coeff i‖ ^ 2 * ‖R.coeff j‖ ^ 2]
  exact sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (Nat.sub_le N i)) fun _ _ _ ↦ by positivity

open Real

/-- If `k ‖c‖ ^ 2 ≤ 1`, the mean of `‖P (c z)‖ ^ (2 k)` on the unit circle is at most the
`k`-th power of the mean of `‖P z‖ ^ 2`. -/
theorem circleAverage_norm_eval_mul_pow_le (P : ℂ[X]) {k : ℕ} {c : ℂ}
    (hc : k * ‖c‖ ^ 2 ≤ 1) :
    circleAverage (fun z ↦ ‖P.eval (c * z)‖ ^ (2 * k)) 0 1 ≤
      circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 ^ k := by
  induction k generalizing c with
  | zero => simp [circleAverage_const]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [circleAverage_const] using
        P.circleAverage_norm_sq_eval_mul_eval_le 1 (a := c) (b := 0) (by simpa using hc)
    have hk' : (0 : ℝ) < k := by positivity
    -- Split `P (c z) ^ (k + 1)` as `V (√k c z) * P (c z)`, where `V z = P (z / √k) ^ k`.
    let V : ℂ[X] := P.comp (.C ((√k : ℝ) : ℂ)⁻¹ * .X) ^ k
    have hV (z : ℂ) : V.eval z = P.eval (((√k : ℝ) : ℂ)⁻¹ * z) ^ k := by simp [V]
    have hsqrt : ((√k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 hk').ne'
    have hsplit := V.circleAverage_norm_sq_eval_mul_eval_le P (a := (√k : ℝ) * c) (b := c) (by
      rw [norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, sq_sqrt hk'.le]
      push_cast at hc
      linarith)
    simp only [hV, mul_assoc, inv_mul_cancel_left₀ hsqrt, ← pow_succ, norm_pow, ← pow_mul,
      mul_comm _ 2] at hsplit
    refine hsplit.trans ?_
    rw [pow_succ]
    gcongr
    · exact circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
    · refine ih ?_
      rw [norm_inv, Complex.norm_real, norm_eq_abs, inv_pow, sq_abs, sq_sqrt hk'.le,
        mul_inv_cancel₀ hk'.ne']

end Polynomial
