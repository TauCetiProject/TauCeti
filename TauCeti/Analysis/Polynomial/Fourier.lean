/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Analysis.Complex.MeanValue
import TauCeti.Analysis.Polynomial.Majorant
import TauCeti.MeasureTheory.Group.Circle

/-!
# Circle means of polynomials

Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage` sums the squared norms of the
coefficients over the support of a complex polynomial. This file gives the same identity for a
sum over `range N`, for every `N` above which all coefficients vanish, and its polarized form for
the mean of `P z * conj (R z)`. It uses them to study the dilations `P (c z)` of polynomials on the
unit circle.

Comparing coefficients, the mean square of a dilation by `‖c‖ ≤ 1` is at most the convex
combination, with weight `‖c‖ ^ 2`, of `‖P 0‖ ^ 2` and the mean square of `P`. By Cauchy–Schwarz,
the mean square of a product `P (a z) R (b z)` of dilated polynomials is at most the product of
the mean squares of `P` and `R` whenever `‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1`. Dilations by `c` and by
`conj c` are adjoint in `L²` of the circle, both on polynomials and on their real parts.

## Main statements

* `Polynomial.sum_range_sq_norm_coeff_eq_circleAverage`: if `p.coeff i = 0` for every `N ≤ i`,
  then `∑ i < N, ‖p.coeff i‖ ^ 2` is the circle average of `‖p z‖ ^ 2` over the unit circle.
* `Polynomial.sum_coeff_mul_conj_coeff_eq_circleAverage`: Parseval's identity for the inner product
  of two polynomials.
* `Polynomial.circleAverage_norm_sq_eval_mul_le`: the mean square of a dilation.
* `Polynomial.circleAverage_eval_mul_mul_conj_eval`,
  `Polynomial.circleAverage_re_eval_mul_mul_re_eval`: the adjoint of a dilation.
* `Polynomial.circleAverage_norm_sq_eval_mul_eval_le`: the contractive product estimate.
-/

public section

open Finset
open scoped ComplexConjugate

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

/-- **Mean squares of dilated polynomials.** For `‖c‖ ≤ 1`, the mean of `‖P (c z)‖ ^ 2` over the
unit circle is at most the convex combination, with weight `‖c‖ ^ 2`, of the value `‖P 0‖ ^ 2` and
the mean of `‖P z‖ ^ 2`. -/
theorem circleAverage_norm_sq_eval_mul_le (P : ℂ[X]) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Real.circleAverage (fun z ↦ ‖P.eval (c * z)‖ ^ 2) 0 1 ≤
      (1 - ‖c‖ ^ 2) * ‖P.eval 0‖ ^ 2 +
        ‖c‖ ^ 2 * Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 := by
  set S := P.comp (.C c * .X)
  have hS : (fun z ↦ ‖P.eval (c * z)‖ ^ 2) = fun z ↦ ‖S.eval z‖ ^ 2 := by
    ext z
    simp [S]
  have hcoeff (n : ℕ) : S.coeff n = P.coeff n * c ^ n := comp_C_mul_X_coeff
  have hP (i : ℕ) (hi : P.natDegree + 1 ≤ i) : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt hi
  have hle : ∑ i ∈ range P.natDegree, ‖S.coeff (i + 1)‖ ^ 2 ≤
      ‖c‖ ^ 2 * ∑ i ∈ range P.natDegree, ‖P.coeff (i + 1)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [hcoeff, norm_mul, norm_pow, mul_pow, mul_comm]
    gcongr
    exact pow_le_of_le_one (norm_nonneg c) hc i.succ_ne_zero
  have hS0 (i : ℕ) (hi : P.natDegree + 1 ≤ i) : S.coeff i = 0 := by rw [hcoeff, hP i hi, zero_mul]
  rw [hS, ← S.sum_range_sq_norm_coeff_eq_circleAverage hS0,
    ← P.sum_range_sq_norm_coeff_eq_circleAverage hP, sum_range_succ', sum_range_succ',
    ← coeff_zero_eq_eval_zero, hcoeff 0, pow_zero, mul_one]
  linarith

/-- **Parseval's identity for two polynomials.** The Hermitian inner product of the coefficients of
`P` and `R` is the average of `P z * conj (R z)` over the unit circle. -/
theorem sum_coeff_mul_conj_coeff_eq_circleAverage (P R : ℂ[X]) :
    ∑ i ∈ P.support, P.coeff i * conj (R.coeff i) =
      Real.circleAverage (fun z ↦ P.eval z * conj (R.eval z)) 0 1 := by
  -- On the circle the product is a combination of powers `z ^ (i - j)`, of mean zero for `i ≠ j`.
  have hexp (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) |1|) : P.eval z * conj (R.eval z) =
      ∑ i ∈ P.support, ∑ j ∈ R.support,
        (P.coeff i * conj (R.coeff j)) • (z - 0) ^ ((i : ℤ) - j) := by
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz1])
    rw [eval_eq_sum, eval_eq_sum, sum_def, sum_def, map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, ← Complex.inv_eq_conj hz1, sub_zero, zpow_sub₀ hz0, zpow_natCast,
      zpow_natCast, smul_eq_mul]
    ring
  have hint (i j : ℕ) : CircleIntegrable
      (fun z ↦ (P.coeff i * conj (R.coeff j)) • (z - 0) ^ ((i : ℤ) - j)) 0 1 :=
    (circleIntegrable_sub_zpow_iff.2 (.inr (.inr (by simp)))).const_fun_smul
  have hmean (i j : ℕ) : Real.circleAverage
      (fun z ↦ (P.coeff i * conj (R.coeff j)) • (z - 0) ^ ((i : ℤ) - j)) 0 1 =
        if i = j then P.coeff i * conj (R.coeff j) else 0 := by
    rw [Real.circleAverage_fun_smul (f := fun z : ℂ ↦ (z - 0) ^ ((i : ℤ) - j)),
      TauCeti.circleAverage_sub_zpow]
    simp [sub_eq_zero]
  rw [Real.circleAverage_congr_sphere hexp,
    Real.circleAverage_fun_sum fun i _ ↦ .fun_sum _ fun j _ ↦ hint i j]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.circleAverage_fun_sum fun j _ ↦ hint i j]
  simp only [hmean, sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero, mul_zero]

/-- Dilation by `c` and dilation by `conj c` are adjoint for the inner product of `L²` of the unit
circle on polynomials. -/
theorem circleAverage_eval_mul_mul_conj_eval (P R : ℂ[X]) (c : ℂ) :
    Real.circleAverage (fun z ↦ P.eval (c * z) * conj (R.eval z)) 0 1 =
      Real.circleAverage (fun z ↦ P.eval z * conj (R.eval (conj c * z))) 0 1 := by
  have hS := sum_coeff_mul_conj_coeff_eq_circleAverage (P.comp (.C c * .X)) R
  have hT := sum_coeff_mul_conj_coeff_eq_circleAverage P (R.comp (.C (conj c) * .X))
  simp only [eval_comp, eval_mul, eval_C, eval_X, comp_C_mul_X_coeff] at hS hT
  rw [← hS, ← hT]
  refine (sum_subset (fun i hi ↦ ?_) fun i _ hi ↦ ?_).trans (sum_congr rfl fun i _ ↦ ?_)
  · rw [mem_support_iff, comp_C_mul_X_coeff] at hi
    exact mem_support_iff.2 (left_ne_zero_of_mul hi)
  · rw [← comp_C_mul_X_coeff, notMem_support_iff.1 hi, zero_mul]
  · rw [map_mul, map_pow, Complex.conj_conj]
    ring

/-- Dilation by `c` and dilation by `conj c` are adjoint for the real inner product of `L²` of the
unit circle on the real parts of polynomials. -/
theorem circleAverage_re_eval_mul_mul_re_eval (P R : ℂ[X]) (c : ℂ) :
    Real.circleAverage (fun z ↦ (P.eval (c * z)).re * (R.eval z).re) 0 1 =
      Real.circleAverage (fun z ↦ (P.eval z).re * (R.eval (conj c * z)).re) 0 1 := by
  have hd (S : ℂ[X]) (a : ℂ) : DiffContOnCl ℂ (fun z ↦ S.eval (a * z)) (Metric.ball 0 |(1 : ℝ)|) :=
    Differentiable.diffContOnCl (by fun_prop)
  have h₁ := (hd P c).circleAverage_re_mul_re (hd R 1)
  have h₂ := (hd P 1).circleAverage_re_mul_re (hd R (conj c))
  simp only [one_mul, mul_zero] at h₁ h₂
  rw [h₁, h₂, circleAverage_eval_mul_mul_conj_eval]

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
  refine (sum_le_sum fun n _ ↦ (norm_sq_coeff_comp_mul_comp_le P R a b n).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hab))).trans ?_
  rw [Finset.Nat.sum_range_sum_antidiagonal fun i j ↦ ‖P.coeff i‖ ^ 2 * ‖R.coeff j‖ ^ 2]
  exact sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (Nat.sub_le N i)) fun _ _ _ ↦ by positivity

end Polynomial
