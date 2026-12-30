/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Analysis.Polynomial.Majorant
import TauCeti.MeasureTheory.Group.Circle

/-!
# Circle means of polynomials

Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage` sums the squared norms of the
coefficients over the support of a complex polynomial. This file gives the same identity for a
sum over `range N`, for every `N` above which all coefficients vanish, and uses it to study the
dilations `P (c z)` of polynomials on the unit circle.

Comparing coefficients, the quadratic mean of a dilation by `‖c‖ ≤ 1` is at most the convex
combination, with weight `‖c‖ ^ 2`, of the value at `0` and the quadratic mean. By Cauchy–Schwarz,
the quadratic mean of a product `P (a z) R (b z)` of dilated polynomials is at most the product of
the quadratic means of `P` and `R` whenever `‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1`. Dilations by `c` and by
`conj c` are adjoint in `L²` of the circle, both on polynomials and on their real parts.

## Main statements

* `Polynomial.sum_range_sq_norm_coeff_eq_circleAverage`: if `p.coeff i = 0` for every `N ≤ i`,
  then `∑ i < N, ‖p.coeff i‖ ^ 2` is the circle average of `‖p z‖ ^ 2` over the unit circle.
* `Polynomial.circleAverage_norm_sq_eval_mul_le`: the mean square of a dilation.
* `Polynomial.circleAverage_eval_mul_mul_conj_eval`,
  `Polynomial.circleAverage_re_eval_mul_mul_re_eval`: the adjoint of a dilation.
* `Polynomial.circleAverage_norm_sq_eval_mul_eval_le`: the contractive product estimate.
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

open ComplexConjugate in
/-- Dilation by `c` and dilation by `conj c` are adjoint for the inner product of `L²` of the unit
circle on polynomials. -/
theorem circleAverage_eval_mul_mul_conj_eval (P R : ℂ[X]) (c : ℂ) :
    Real.circleAverage (fun z ↦ P.eval (c * z) * conj (R.eval z)) 0 1 =
      Real.circleAverage (fun z ↦ P.eval z * conj (R.eval (conj c * z))) 0 1 := by
  have hint (P R : ℂ[X]) (a b : ℂ) :
      CircleIntegrable (fun z ↦ P.eval (a * z) * conj (R.eval (b * z))) 0 1 :=
    (Continuous.continuousOn (by fun_prop)).circleIntegrable'
  have hL (P R : ℂ[X]) := hint P R c 1
  have hR (P R : ℂ[X]) := hint P R 1 (conj c)
  simp only [one_mul] at hL hR
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [eval_add, add_mul]
    rw [Real.circleAverage_fun_add (hL _ _) (hL _ _), Real.circleAverage_fun_add (hR _ _) (hR _ _),
      h₁, h₂]
  | monomial n a =>
    induction R using Polynomial.induction_on' with
    | add R₁ R₂ h₁ h₂ =>
      simp only [eval_add, map_add, mul_add]
      rw [Real.circleAverage_fun_add (hL _ _) (hL _ _),
        Real.circleAverage_fun_add (hR _ _) (hR _ _), h₁, h₂]
    | monomial m b =>
      -- Both integrands are multiples of `z ^ (n - m)`, whose mean vanishes unless `n = m`.
      have key (d : ℂ) : Real.circleAverage (fun z ↦ d * (z ^ n * conj z ^ m)) 0 1 =
          d * if (n : ℤ) - m = 0 then 1 else 0 := by
        rw [← TauCeti.circleAverage_sub_zpow (c := 0) (R := 1), ← smul_eq_mul,
          ← Real.circleAverage_fun_smul]
        refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
        have hz1 : ‖z‖ = 1 := by simpa using hz
        have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz1])
        simp only [smul_eq_mul, sub_zero]
        rw [← Complex.inv_eq_conj hz1, zpow_sub₀ hz0, zpow_natCast, zpow_natCast, inv_pow,
          div_eq_mul_inv]
      have h₁ := key (a * c ^ n * conj b)
      have h₂ := key (a * c ^ m * conj b)
      have hnm : (a * c ^ n * conj b * if (n : ℤ) - m = 0 then 1 else 0) =
          a * c ^ m * conj b * if (n : ℤ) - m = 0 then 1 else 0 := by
        split_ifs with h
        · rw [show n = m by omega]
        · simp
      simp only [eval_monomial, map_mul, map_pow, Complex.conj_conj, mul_pow]
      refine Eq.trans ?_ ((h₁.trans (hnm.trans h₂.symm)).trans ?_) <;>
        (congr 1; funext z; ring)

open ComplexConjugate in
/-- Dilation by `c` and dilation by `conj c` are adjoint for the real inner product of `L²` of the
unit circle on the real parts of polynomials. -/
theorem circleAverage_re_eval_mul_mul_re_eval (P R : ℂ[X]) (c : ℂ) :
    Real.circleAverage (fun z ↦ (P.eval (c * z)).re * (R.eval z).re) 0 1 =
      Real.circleAverage (fun z ↦ (P.eval z).re * (R.eval (conj c * z)).re) 0 1 := by
  -- Split `re u * re v = re (u * v + u * conj v) / 2`; the means of `u * v` are values at `0`.
  have key (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
      Real.circleAverage (fun z ↦ (F z).re * (G z).re) 0 1 =
        ((F 0 * G 0).re + (Real.circleAverage (fun z ↦ F z * conj (G z)) 0 1).re) / 2 := by
    have hFc := hF.continuous
    have hGc := hG.continuous
    have h₁ : CircleIntegrable (fun z ↦ F z * G z) 0 1 :=
      (Continuous.continuousOn (by fun_prop)).circleIntegrable'
    have h₂ : CircleIntegrable (fun z ↦ F z * conj (G z)) 0 1 :=
      (Continuous.continuousOn (by fun_prop)).circleIntegrable'
    have hmean : Real.circleAverage (fun z ↦ F z * G z) 0 1 = F 0 * G 0 :=
      (hF.mul hG).diffContOnCl.circleAverage
    rw [← hmean, ← Complex.add_re, ← Real.circleAverage_fun_add h₁ h₂, div_eq_inv_mul,
      ← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm
        (f := fun z ↦ F z * G z + F z * conj (G z)) (h₁.add h₂), ← smul_eq_mul,
      ← Real.circleAverage_fun_smul]
    congr 1
    funext z
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, smul_eq_mul]
    ring
  rw [key (fun z ↦ P.eval (c * z)) (fun z ↦ R.eval z) (by fun_prop) (by fun_prop),
    key (fun z ↦ P.eval z) (fun z ↦ R.eval (conj c * z)) (by fun_prop) (by fun_prop),
    circleAverage_eval_mul_mul_conj_eval]
  simp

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
