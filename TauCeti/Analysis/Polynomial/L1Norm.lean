/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Algebra.Polynomial.Expand

/-!
# The coefficient l¹-norm of a polynomial

This file defines the coefficient l¹-norm (also called the coefficient length) of a
polynomial and develops its basic estimates. In particular, it is subadditive and
submultiplicative, controls evaluation, and behaves predictably under translation and Hasse
differentiation. These bounds are useful when constructing auxiliary polynomials with controlled
coefficients.

## Main definitions

* `Polynomial.l1Norm`: the sum of the norms of the nonzero coefficients.

## Main results

* `Polynomial.l1Norm_add_le`, `Polynomial.l1Norm_mul_le` and `Polynomial.l1Norm_prod_le`: the
  triangle and product bounds.
* `Polynomial.norm_eval_le_l1Norm_mul`: the evaluation bound, and
  `Polynomial.norm_eval_le_add_one_mul_supNorm_mul`: its form in terms of the sup norm.
* `Polynomial.norm_eval_le_l1Norm_mul_pow_of_X_pow_dvd`: the evaluation bound with a factor
  `‖z‖ ^ N` for a polynomial divisible by `X ^ N`.
* `Polynomial.norm_eval_le_add_one_mul_mul_pow`: the evaluation bound `(n + 1) c Aⁿ` on the disc
  of radius `A` under the homogeneous coefficient bounds `‖cᵢ‖ ≤ c Aⁿ⁻ⁱ`.
* `Polynomial.l1Norm_comp_le` and `Polynomial.l1Norm_comp_X_add_C_le`: the composition and
  translation bounds.
* `Polynomial.l1Norm_hasseDeriv_le` and `Polynomial.l1Norm_hasseDeriv_le_pow`: Hasse derivative
  bounds in terms of the degree and coefficient length.
* `Polynomial.l1Norm_expand`, `Polynomial.l1Norm_mul_X_pow` and `Polynomial.l1Norm_map`:
  invariance under expansion, shifts and norm-preserving coefficient maps.
* `Polynomial.l1Norm_divX` and `Polynomial.norm_coeff_zero_le_norm_mul_l1Norm_divX`: the
  l¹-norm of `P.divX`, and the bound `‖P.coeff 0‖ ≤ ‖z‖ ‖P.divX‖₁` at a root `z` in the closed
  unit ball.
* `Polynomial.norm_coeff_divByMonic_X_sub_C_le_l1Norm`: the quotient coefficient bound from
  Mathlib's synthetic-division formula.
* `Polynomial.norm_eval_le_l1Norm_mul_of_mul_X_sub_C_pow_eq`: the values near `a` of the
  quotient of a polynomial by a power of `X - a`.
* `Polynomial.l1Norm_aeval_homogenize_le`: the bound `‖p‖∞ (‖g‖₁ + ‖h‖₁) ^ n` after substituting
  `g` and `h` into the homogenization of degree `n` of `p`.
* `Polynomial.l1Norm_toMvPolynomial`: embedding a polynomial as a polynomial in one variable of
  a multivariate polynomial ring preserves its coefficient l¹-norm.
* `PowerSeries.l1Norm_trunc_le`: the bound `N M` for the truncation below degree `N` of a power
  series whose coefficients below degree `N` have norm at most `M`.

## References

* J.-H. Evertse, *Diophantine Approximation*, Chapter 6, Section 6.2.
-/

public section

namespace Polynomial

variable {R : Type*} [SeminormedRing R]

/-- The coefficient l¹-norm of a polynomial, namely the sum of the norms of its nonzero
coefficients. This is also called the coefficient length. -/
noncomputable def l1Norm (P : R[X]) : ℝ := P.sum fun _ a ↦ ‖a‖

/-- The coefficient l¹-norm is the sum over the support. -/
theorem l1Norm_eq_sum_support (P : R[X]) :
    P.l1Norm = ∑ i ∈ P.support, ‖P.coeff i‖ := by
  rw [l1Norm, sum_def]

/-- The coefficient l¹-norm is the sum over any finite set containing the support. -/
theorem l1Norm_eq_sum_of_support_subset (P : R[X]) {s : Finset ℕ} (h : P.support ⊆ s) :
    P.l1Norm = ∑ i ∈ s, ‖P.coeff i‖ :=
  sum_eq_of_subset _ (fun _ ↦ norm_zero) h

/-- The coefficient l¹-norm is the sum through the natural degree. -/
theorem l1Norm_eq_sum_range (P : R[X]) :
    P.l1Norm = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ :=
  P.l1Norm_eq_sum_of_support_subset fun i hi ↦
    Finset.mem_range.2 (Nat.lt_succ_iff.2 (le_natDegree_of_mem_supp i hi))

/-- Substituting a positive power of `X` leaves the coefficient l¹-norm unchanged. -/
@[simp] theorem l1Norm_expand {S : Type*} [SeminormedCommRing S] (P : S[X]) {m : ℕ} (hm : 0 < m) :
    (expand S m P).l1Norm = P.l1Norm := by
  rw [l1Norm_eq_sum_support, P.support_expand hm, Finset.sum_map, l1Norm_eq_sum_support]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg norm (coeff_expand_mul' hm P n)

/-- A sum over the support of coefficient norms weighted by factors bounded by `c` is at most
`c` times the coefficient l¹-norm. -/
theorem sum_support_norm_coeff_mul_le (P : R[X]) (f : ℕ → ℝ) {c : ℝ}
    (hf : ∀ i ∈ P.support, f i ≤ c) :
    ∑ i ∈ P.support, ‖P.coeff i‖ * f i ≤ P.l1Norm * c := by
  rw [l1Norm_eq_sum_support, Finset.sum_mul]
  gcongr with i hi
  exact hf i hi

/-- The zero polynomial has coefficient l¹-norm zero. -/
@[simp]
theorem l1Norm_zero : (0 : R[X]).l1Norm = 0 := by
  simp [l1Norm]

/-- The coefficient l¹-norm is nonnegative. -/
theorem l1Norm_nonneg (P : R[X]) : 0 ≤ P.l1Norm := by
  simp only [l1Norm_eq_sum_support]
  positivity

/-- The coefficient l¹-norm of a constant polynomial is the norm of its value. -/
@[simp]
theorem l1Norm_C (a : R) : (C a).l1Norm = ‖a‖ := by
  simp [l1Norm]

/-- The coefficient l¹-norm of a monomial is the norm of its coefficient. -/
@[simp]
theorem l1Norm_monomial (n : ℕ) (a : R) : (monomial n a).l1Norm = ‖a‖ := by
  simp [l1Norm]

/-- The unit polynomial has coefficient l¹-norm one when the coefficient norm preserves one. -/
@[simp]
theorem l1Norm_one [NormOneClass R] : (1 : R[X]).l1Norm = 1 := by
  rw [← C_1, l1Norm_C, norm_one]

/-- The polynomial `X` has coefficient l¹-norm one when the coefficient norm preserves one. -/
@[simp]
theorem l1Norm_X [NormOneClass R] : (X : R[X]).l1Norm = 1 := by
  rw [← monomial_one_one_eq_X, l1Norm_monomial, norm_one]

/-- The powers of `X` have coefficient l¹-norm one when the coefficient norm preserves one. -/
@[simp]
theorem l1Norm_X_pow [NormOneClass R] (n : ℕ) : (X ^ n : R[X]).l1Norm = 1 := by
  rw [← monomial_one_right_eq_X_pow, l1Norm_monomial, norm_one]

/-- The linear polynomial `X - C a` has coefficient l¹-norm `1 + ‖a‖` when the coefficient norm
preserves one. -/
@[simp]
theorem l1Norm_X_sub_C [NormOneClass R] (a : R) : (X - C a).l1Norm = 1 + ‖a‖ := by
  have : Nontrivial R := NormOneClass.nontrivial
  simp [l1Norm_eq_sum_range, Finset.sum_range_succ, coeff_X, coeff_C, add_comm]

/-- Negating a polynomial does not change its coefficient l¹-norm. -/
@[simp]
theorem l1Norm_neg (P : R[X]) : (-P).l1Norm = P.l1Norm := by
  simp only [l1Norm_eq_sum_range, natDegree_neg, coeff_neg, norm_neg]

/-- Multiplying by a power of `X` shifts the coefficients, so it does not change the coefficient
l¹-norm. -/
@[simp]
theorem l1Norm_mul_X_pow (P : R[X]) (n : ℕ) : (P * X ^ n).l1Norm = P.l1Norm := by
  classical
  rw [l1Norm_eq_sum_of_support_subset (s := P.support.map (addRightEmbedding n)),
    Finset.sum_map, l1Norm_eq_sum_support]
  · simp only [addRightEmbedding_apply, coeff_mul_X_pow]
  · intro d hd
    rw [mem_support_iff, coeff_mul_X_pow'] at hd
    split_ifs at hd with h
    · exact Finset.mem_map.2 ⟨d - n, mem_support_iff.2 hd, Nat.sub_add_cancel h⟩
    · exact absurd rfl hd

/-- A norm-preserving ring homomorphism preserves the coefficient l¹-norm. -/
theorem l1Norm_map (P : R[X]) {S : Type*} [SeminormedRing S] (f : R →+* S)
    (hf : ∀ x, ‖f x‖ = ‖x‖) : (P.map f).l1Norm = P.l1Norm := by
  rw [l1Norm_eq_sum_of_support_subset _ (support_map_subset f P), l1Norm_eq_sum_support]
  simp only [coeff_map, hf]

/-- The norm of each coefficient is at most the coefficient l¹-norm. -/
theorem norm_coeff_le_l1Norm (P : R[X]) (i : ℕ) : ‖P.coeff i‖ ≤ P.l1Norm := by
  rw [l1Norm_eq_sum_support]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (P.coeff j)) hi
  · rw [notMem_support_iff.mp hi, norm_zero]
    exact P.l1Norm_nonneg

/-- Dividing by `X - C z` with `‖z‖ ≤ 1` bounds each quotient coefficient by the coefficient
l¹-norm of the dividend. The estimate also applies when the remainder is nonzero. -/
theorem norm_coeff_divByMonic_X_sub_C_le_l1Norm (p : R[X])
    {z : R} (hz : ‖z‖ ≤ 1) (i : ℕ) : ‖(p /ₘ (X - C z)).coeff i‖ ≤ p.l1Norm := by
  rw [coeff_divByMonic_X_sub_C, l1Norm_eq_sum_range]
  calc
    _ ≤ ∑ j ∈ Finset.Icc (i + 1) p.natDegree, ‖p.coeff j‖ := by
      refine norm_sum_le_of_le _ fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos (j - (i + 1)) with he | he
      · rw [he, pow_zero, one_mul]
      · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
          ((norm_pow_le' z he).trans (pow_le_one₀ (norm_nonneg _) hz)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
      (fun j _ _ ↦ norm_nonneg _)

/-- The coefficient sup norm is at most the coefficient l¹-norm. -/
theorem supNorm_le_l1Norm (P : R[X]) : P.supNorm ≤ P.l1Norm := by
  obtain ⟨i, hi⟩ := P.exists_eq_supNorm
  rw [hi]
  exact P.norm_coeff_le_l1Norm i

/-- The coefficient l¹-norm is at most the number of possible coefficients times the sup norm. -/
theorem l1Norm_le_natDegree_add_one_mul_supNorm (P : R[X]) :
    P.l1Norm ≤ (P.natDegree + 1) * P.supNorm := by
  rw [l1Norm_eq_sum_range]
  calc
    ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ ≤
        ∑ _i ∈ Finset.range (P.natDegree + 1), P.supNorm :=
      Finset.sum_le_sum fun i _ ↦ P.le_supNorm i
    _ = (P.natDegree + 1) * P.supNorm := by simp

/-- Over a normed ring, the coefficient l¹-norm vanishes exactly for the zero polynomial. -/
@[simp]
theorem l1Norm_eq_zero_iff {A : Type*} [NormedRing A] (P : A[X]) : P.l1Norm = 0 ↔ P = 0 := by
  constructor
  · intro hP
    exact AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ norm_eq_zero.mp <|
      le_antisymm (hP ▸ P.norm_coeff_le_l1Norm i) (norm_nonneg _)
  · rintro rfl
    exact l1Norm_zero

/-- The coefficient l¹-norm satisfies the triangle inequality. -/
theorem l1Norm_add_le (P Q : R[X]) : (P + Q).l1Norm ≤ P.l1Norm + Q.l1Norm := by
  classical
  rw [(P + Q).l1Norm_eq_sum_of_support_subset support_add,
    P.l1Norm_eq_sum_of_support_subset Finset.subset_union_left,
    Q.l1Norm_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [coeff_add] using norm_add_le (P.coeff i) (Q.coeff i)

/-- The coefficient l¹-norm of a difference is at most the sum of the coefficient l¹-norms. -/
theorem l1Norm_sub_le (P Q : R[X]) : (P - Q).l1Norm ≤ P.l1Norm + Q.l1Norm := by
  simpa only [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le P (-Q)

/-- The coefficient l¹-norm of a finite sum is at most the sum of the coefficient l¹-norms. -/
theorem l1Norm_sum_le {S : Type*} (s : Finset S) (P : S → R[X]) :
    (∑ i ∈ s, P i).l1Norm ≤ ∑ i ∈ s, (P i).l1Norm :=
  s.le_sum_of_subadditive l1Norm l1Norm_zero.le l1Norm_add_le P

/-- The coefficient l¹-norm is submultiplicative. -/
theorem l1Norm_mul_le (P Q : R[X]) : (P * Q).l1Norm ≤ P.l1Norm * Q.l1Norm := by
  classical
  rw [mul_eq_sum_sum]
  calc
    (∑ i ∈ P.support, Q.sum fun j a ↦ monomial (i + j) (P.coeff i * a)).l1Norm
        ≤ ∑ i ∈ P.support, (Q.sum fun j a ↦ monomial (i + j) (P.coeff i * a)).l1Norm :=
      l1Norm_sum_le P.support _
    _ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * Q.l1Norm := by
      gcongr with i _
      rw [sum_def]
      calc
        (∑ j ∈ Q.support, monomial (i + j) (P.coeff i * Q.coeff j)).l1Norm
            ≤ ∑ j ∈ Q.support,
                (monomial (i + j) (P.coeff i * Q.coeff j)).l1Norm :=
          l1Norm_sum_le Q.support _
        _ ≤ ∑ j ∈ Q.support, ‖P.coeff i‖ * ‖Q.coeff j‖ := by
          gcongr with j _
          simpa only [l1Norm_monomial] using norm_mul_le (P.coeff i) (Q.coeff j)
        _ = ‖P.coeff i‖ * Q.l1Norm := by
          rw [l1Norm_eq_sum_support, Finset.mul_sum]
    _ = P.l1Norm * Q.l1Norm := by
      simp only [l1Norm_eq_sum_support, Finset.sum_mul]

/-- Evaluation is controlled by coefficient length and the largest power of the evaluation
point permitted by the degree. -/
theorem norm_eval_le_l1Norm_mul (P : R[X]) (z : R) :
    ‖P.eval z‖ ≤ P.l1Norm * max 1 ‖z‖ ^ P.natDegree := by
  rw [eval_eq_sum, sum_def]
  calc
    ‖∑ i ∈ P.support, P.coeff i * z ^ i‖ ≤ ∑ i ∈ P.support, ‖P.coeff i * z ^ i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * ‖z‖ ^ i := by
      gcongr with i
      rcases i.eq_zero_or_pos with rfl | hi
      · simp
      · exact (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le' z hi)
    _ ≤ P.l1Norm * max 1 ‖z‖ ^ P.natDegree :=
      P.sum_support_norm_coeff_mul_le _ fun i hi ↦
        (pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) i).trans
          (pow_le_pow_right₀ (le_max_left 1 ‖z‖) (le_natDegree_of_mem_supp i hi))

/-- Polynomial evaluation is uniformly bounded on every ball about zero. -/
theorem exists_pos_forall_norm_eval_le (p : R[X]) (r : ℝ) :
    ∃ M > 0, ∀ z ∈ Metric.ball (0 : R) r, ‖p.eval z‖ ≤ M := by
  have hp := p.l1Norm_nonneg
  refine ⟨p.l1Norm * max 1 r ^ p.natDegree + 1, by positivity, fun z hz ↦ ?_⟩
  refine (p.norm_eval_le_l1Norm_mul z).trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  have := (mem_ball_zero_iff.1 hz).le
  gcongr

/-- If `X ^ N` divides `P`, then the value of `P` at `z` has at least the order `‖z‖ ^ N`:
`‖P(z)‖ ≤ ‖P‖₁ ‖z‖ ^ N max(1, ‖z‖) ^ deg P`. -/
theorem norm_eval_le_l1Norm_mul_pow_of_X_pow_dvd {P : R[X]} {N : ℕ} (hP : X ^ N ∣ P) (z : R) :
    ‖P.eval z‖ ≤ P.l1Norm * ‖z‖ ^ N * max 1 ‖z‖ ^ P.natDegree := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using P.norm_eval_le_l1Norm_mul z
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim P 0]
  obtain ⟨Q, rfl⟩ := hP
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  rw [X_pow_mul, l1Norm_mul_X_pow, eval_mul_X_pow, natDegree_mul_X_pow _ hQ]
  calc _ ≤ ‖Q.eval z‖ * ‖z‖ ^ N := (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le' z hN)
    _ ≤ Q.l1Norm * max 1 ‖z‖ ^ (Q.natDegree + N) * ‖z‖ ^ N := by
      gcongr
      refine (Q.norm_eval_le_l1Norm_mul z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_add_right _ _)) Q.l1Norm_nonneg)
    _ = _ := by ring

/-- The coefficient l¹-norm of `P.divX` is the sum of the norms of the coefficients of `P` of
positive index. -/
theorem l1Norm_divX (P : R[X]) :
    P.divX.l1Norm = ∑ i ∈ Finset.Ioc 0 P.natDegree, ‖P.coeff i‖ := by
  rw [l1Norm_eq_sum_of_support_subset (s := Finset.range P.natDegree)]
  · simp only [coeff_divX]
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i ↦ ‖P.coeff i‖),
      Finset.Ico_add_one_add_one_eq_Ioc]
  · intro i hi
    rw [mem_support_iff, coeff_divX] at hi
    exact Finset.mem_range.2 (Nat.lt_of_succ_le (le_natDegree_of_ne_zero hi))

/-- At a root `z` of `P` with `‖z‖ ≤ 1`, the constant coefficient satisfies
`‖P.coeff 0‖ ≤ ‖z‖ * ‖P.divX‖₁`, since `P.coeff 0 = -(P.divX.eval z * z)`. -/
theorem norm_coeff_zero_le_norm_mul_l1Norm_divX {P : R[X]} {z : R} (hz : P.IsRoot z)
    (hz1 : ‖z‖ ≤ 1) : ‖P.coeff 0‖ ≤ ‖z‖ * P.divX.l1Norm := by
  have h : P.divX.eval z * z + P.coeff 0 = 0 := by
    simpa [X_mul, hz.eq_zero] using congrArg (eval z) (X_mul_divX_add P)
  have hq : ‖P.divX.eval z‖ ≤ P.divX.l1Norm := by
    simpa [max_eq_left hz1] using P.divX.norm_eval_le_l1Norm_mul z
  calc ‖P.coeff 0‖ = ‖P.divX.eval z * z‖ := by rw [eq_neg_of_add_eq_zero_right h, norm_neg]
    _ ≤ ‖P.divX.eval z‖ * ‖z‖ := norm_mul_le _ _
    _ ≤ ‖z‖ * P.divX.l1Norm := by rw [mul_comm]; gcongr

/-- Evaluation is controlled by the coefficient sup norm: for `P` of degree at most `n`,
`‖P(z)‖ ≤ (n + 1) ‖P‖_∞ max(1, ‖z‖) ^ n`. -/
theorem norm_eval_le_add_one_mul_supNorm_mul {P : R[X]} {n : ℕ}
    (hP : P.natDegree ≤ n) (z : R) :
    ‖P.eval z‖ ≤ (n + 1) * P.supNorm * max 1 ‖z‖ ^ n := by
  refine (norm_eval_le_l1Norm_mul P z).trans ?_
  have := P.supNorm_nonneg
  gcongr
  · exact P.l1Norm_le_natDegree_add_one_mul_supNorm.trans (by gcongr)
  · exact le_max_left _ _

/-- **Evaluation on a disc under homogeneous coefficient bounds.** If `P` has degree at most `n`
and its coefficient of `Xⁱ` has norm at most `c Aⁿ⁻ⁱ` for every `i ≤ n`, then
`‖P(z)‖ ≤ (n + 1) c Aⁿ` whenever `‖z‖ ≤ A`. This is the bound for the coefficients of a monic
polynomial whose roots lie in a disc of radius proportional to `A`. -/
theorem norm_eval_le_add_one_mul_mul_pow {P : R[X]} {n : ℕ} (hP : P.natDegree ≤ n) {c A : ℝ}
    (hc : ∀ i ≤ n, ‖P.coeff i‖ ≤ c * A ^ (n - i)) {z : R} (hz : ‖z‖ ≤ A) :
    ‖P.eval z‖ ≤ (n + 1) * c * A ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  calc
    ‖∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i‖ ≤
        ∑ i ∈ Finset.range (n + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), c * A ^ n := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hle : ‖P.coeff i * z ^ i‖ ≤ ‖P.coeff i‖ * ‖z‖ ^ i := by
        rcases i.eq_zero_or_pos with rfl | hi₀
        · simp
        · exact (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le' z hi₀)
      calc
        ‖P.coeff i * z ^ i‖ ≤ c * A ^ (n - i) * A ^ i :=
          hle.trans (mul_le_mul (hc i hi) (pow_le_pow_left₀ (norm_nonneg z) hz i)
            (pow_nonneg (norm_nonneg z) i) ((norm_nonneg _).trans (hc i hi)))
        _ = c * A ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    _ = (n + 1) * c * A ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_assoc]

/-- Taking a positive power raises the coefficient l¹-norm by at most the same power. -/
theorem l1Norm_pow_le_of_ne_zero (P : R[X]) {n : ℕ} (hn : n ≠ 0) :
    (P ^ n).l1Norm ≤ P.l1Norm ^ n := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
      rcases eq_or_ne n 0 with rfl | h0
      · simp only [zero_add, pow_one, le_refl]
      · rw [pow_succ, pow_succ]
        exact (l1Norm_mul_le _ _).trans
          (mul_le_mul (ih h0) le_rfl P.l1Norm_nonneg (pow_nonneg P.l1Norm_nonneg n))

/-- Taking a power raises the coefficient l¹-norm by at most the same power. -/
theorem l1Norm_pow_le [NormOneClass R] (P : R[X]) (n : ℕ) :
    (P ^ n).l1Norm ≤ P.l1Norm ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero, l1Norm_one, le_refl]
  · exact P.l1Norm_pow_le_of_ne_zero hn

/-- The coefficient l¹-norm of a finite product is at most the product of the coefficient
l¹-norms. -/
theorem l1Norm_prod_le {A : Type*} [SeminormedCommRing A] [NormOneClass A] {ι : Type*}
    (s : Finset ι) (P : ι → A[X]) : (∏ i ∈ s, P i).l1Norm ≤ ∏ i ∈ s, (P i).l1Norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1Norm_nonneg _))

/-- The coefficient l¹-norm of a composition `P.comp Q` is at most that of `P` times
`max 1 Q.l1Norm ^ P.natDegree`. -/
theorem l1Norm_comp_le (P Q : R[X]) :
    (P.comp Q).l1Norm ≤ P.l1Norm * max 1 Q.l1Norm ^ P.natDegree := by
  rw [comp_eq_sum_left, sum_def]
  calc
    (∑ i ∈ P.support, C (P.coeff i) * Q ^ i).l1Norm ≤
        ∑ i ∈ P.support, (C (P.coeff i) * Q ^ i).l1Norm :=
      l1Norm_sum_le P.support _
    _ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * Q.l1Norm ^ i := by
      gcongr with i
      rcases i.eq_zero_or_pos with rfl | hi
      · simp [l1Norm_C]
      · exact (l1Norm_mul_le _ _).trans <| by
          rw [l1Norm_C]
          gcongr
          exact Q.l1Norm_pow_le_of_ne_zero hi.ne'
    _ ≤ P.l1Norm * max 1 Q.l1Norm ^ P.natDegree :=
      P.sum_support_norm_coeff_mul_le _ fun i hi ↦
        (pow_le_pow_left₀ Q.l1Norm_nonneg (le_max_right 1 Q.l1Norm) i).trans
          (pow_le_pow_right₀ (le_max_left 1 Q.l1Norm) (le_natDegree_of_mem_supp i hi))

/-- The coefficient l¹-norm of the linear polynomial `C c * X + C d` is at most
`‖c‖ + ‖d‖`. -/
theorem l1Norm_C_mul_X_add_C_le (c d : R) : (C c * X + C d).l1Norm ≤ ‖c‖ + ‖d‖ := by
  rw [C_mul_X_eq_monomial]
  simpa only [l1Norm_monomial, l1Norm_C] using l1Norm_add_le (monomial 1 c) (C d)

/-- Multiplying by `X + C a` multiplies the coefficient l¹-norm by at most `1 + ‖a‖`. -/
theorem l1Norm_mul_X_add_C_le (Q : R[X]) (a : R) :
    (Q * (X + C a)).l1Norm ≤ Q.l1Norm * (1 + ‖a‖) := by
  calc
    (Q * (X + C a)).l1Norm = (Q * X + Q * C a).l1Norm := by rw [mul_add]
    _ ≤ (Q * X).l1Norm + (Q * C a).l1Norm := l1Norm_add_le _ _
    _ ≤ Q.l1Norm + Q.l1Norm * ‖a‖ := by
      gcongr
      · simpa only [pow_one] using (Q.l1Norm_mul_X_pow 1).le
      · simpa only [l1Norm_C] using l1Norm_mul_le Q (C a)
    _ = Q.l1Norm * (1 + ‖a‖) := by ring

/-- Multiplying by `X - C a` multiplies the coefficient l¹-norm by at most `1 + ‖a‖`. -/
theorem l1Norm_mul_X_sub_C_le (Q : R[X]) (a : R) :
    (Q * (X - C a)).l1Norm ≤ Q.l1Norm * (1 + ‖a‖) := by
  simpa [sub_eq_add_neg] using l1Norm_mul_X_add_C_le Q (-a)

/-- The coefficient l¹-norm of the translate `P.comp (X + C a)` is at most
`(1 + ‖a‖) ^ natDegree` times that of `P`. -/
theorem l1Norm_comp_X_add_C_le (P : R[X]) (a : R) :
    (P.comp (X + C a)).l1Norm ≤ P.l1Norm * (1 + ‖a‖) ^ P.natDegree := by
  have hpow (Q : R[X]) (i : ℕ) : (Q * (X + C a) ^ i).l1Norm ≤ Q.l1Norm * (1 + ‖a‖) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
      exact (l1Norm_mul_X_add_C_le _ a).trans (by gcongr)
  rw [comp_eq_sum_left, sum_def]
  calc
    (∑ i ∈ P.support, C (P.coeff i) * (X + C a) ^ i).l1Norm ≤
        ∑ i ∈ P.support, (C (P.coeff i) * (X + C a) ^ i).l1Norm :=
      l1Norm_sum_le P.support _
    _ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * (1 + ‖a‖) ^ i := by
      gcongr with i
      simpa only [l1Norm_C] using hpow (C (P.coeff i)) i
    _ ≤ P.l1Norm * (1 + ‖a‖) ^ P.natDegree :=
      P.sum_support_norm_coeff_mul_le _ fun i hi ↦
        pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg a)) (le_natDegree_of_mem_supp i hi)

/-- The coefficient l¹-norm of the `k`-th Hasse derivative is at most `2 ^ natDegree` times
that of `P`. -/
theorem l1Norm_hasseDeriv_le (P : R[X]) (k : ℕ) :
    (hasseDeriv k P).l1Norm ≤ 2 ^ P.natDegree * P.l1Norm := by
  rw [hasseDeriv_apply, sum_def, mul_comm]
  calc
    (∑ i ∈ P.support, monomial (i - k) ((i.choose k : R) * P.coeff i)).l1Norm ≤
        ∑ i ∈ P.support, (monomial (i - k) ((i.choose k : R) * P.coeff i)).l1Norm :=
      l1Norm_sum_le P.support _
    _ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * (i.choose k : ℝ) := by
      gcongr with i
      rw [l1Norm_monomial, ← nsmul_eq_mul, mul_comm]
      exact norm_nsmul_le
    _ ≤ P.l1Norm * 2 ^ P.natDegree :=
      P.sum_support_norm_coeff_mul_le _ fun i hi ↦ by
        exact_mod_cast (Nat.choose_le_two_pow i k).trans
          (Nat.pow_le_pow_right (by omega) (le_natDegree_of_mem_supp i hi))

/-- The coefficient length of a Hasse derivative of `P` is at most `(2 ^ δ) ^ r C₁ ^ r` when
`P` has degree at most `δ r` and coefficient length at most `C₁ ^ r`. -/
theorem l1Norm_hasseDeriv_le_pow {P : R[X]} {k r : ℕ} {δ C₁ : ℝ}
    (hP : (P.natDegree : ℝ) ≤ δ * r) (hPC : P.l1Norm ≤ C₁ ^ r) :
    (hasseDeriv k P).l1Norm ≤ (2 ^ δ) ^ r * C₁ ^ r :=
  (P.l1Norm_hasseDeriv_le k).trans <|
    mul_le_mul (Real.pow_le_rpow_pow_of_le_mul one_le_two hP) hPC P.l1Norm_nonneg (by positivity)

section CommRing

variable {A : Type*} [SeminormedCommRing A]

/-- If `V * (X - a) ^ m = W`, then `V` is bounded on the closed unit ball around `a` by the
coefficient l¹-norm of `W` times `(1 + ‖a‖) ^ natDegree W`. -/
theorem norm_eval_le_l1Norm_mul_of_mul_X_sub_C_pow_eq {V W : A[X]} {a z : A} {m : ℕ}
    (h : V * (X - C a) ^ m = W) (hz : ‖z - a‖ ≤ 1) :
    ‖V.eval z‖ ≤ W.l1Norm * (1 + ‖a‖) ^ W.natDegree := by
  have hshift : V.comp (X + C a) * X ^ m = W.comp (X + C a) := by
    rw [← h, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  calc
    ‖V.eval z‖ = ‖(V.comp (X + C a)).eval (z - a)‖ := by
      rw [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
    _ ≤ (V.comp (X + C a)).l1Norm * max 1 ‖z - a‖ ^ (V.comp (X + C a)).natDegree :=
      norm_eval_le_l1Norm_mul _ _
    _ = (W.comp (X + C a)).l1Norm := by
      rw [max_eq_left hz, one_pow, mul_one, ← hshift, l1Norm_mul_X_pow]
    _ ≤ W.l1Norm * (1 + ‖a‖) ^ W.natDegree := l1Norm_comp_X_add_C_le W a

/-- Substituting `g` and `h` for the two variables of the homogenization of degree `n` of `p`
gives a polynomial of coefficient l¹-norm at most `‖p‖∞ (‖g‖₁ + ‖h‖₁) ^ n`, where `‖p‖∞` is the
coefficient sup norm of `p`. -/
theorem l1Norm_aeval_homogenize_le (p : A[X]) (n : ℕ) (g h : A[X]) :
    (MvPolynomial.aeval ![g, h] (p.homogenize n)).l1Norm ≤
      p.supNorm * (g.l1Norm + h.l1Norm) ^ n := by
  have hg := g.l1Norm_nonneg
  have hh := h.l1Norm_nonneg
  rw [aeval_homogenize_eq_sum]
  refine (l1Norm_sum_le _ _).trans ?_
  calc ∑ kl ∈ Finset.antidiagonal n,
        (algebraMap A A[X] (p.coeff kl.1) * (g ^ kl.1 * h ^ kl.2)).l1Norm
      ≤ ∑ kl ∈ Finset.antidiagonal n, p.supNorm * (g.l1Norm ^ kl.1 * h.l1Norm ^ kl.2) := by
        refine Finset.sum_le_sum fun kl _ ↦ ?_
        rw [algebraMap_eq]
        by_cases h0 : kl.1 = 0 ∧ kl.2 = 0
        · simpa [h0.1, h0.2, l1Norm_C] using p.le_supNorm kl.1
        · have hkl : (g ^ kl.1 * h ^ kl.2).l1Norm ≤ g.l1Norm ^ kl.1 * h.l1Norm ^ kl.2 := by
            rcases eq_or_ne kl.1 0 with h1 | h1
            · simpa [h1] using h.l1Norm_pow_le_of_ne_zero (fun h2 ↦ h0 ⟨h1, h2⟩)
            · rcases eq_or_ne kl.2 0 with h2 | h2
              · simpa [h2] using g.l1Norm_pow_le_of_ne_zero h1
              · exact (l1Norm_mul_le _ _).trans (mul_le_mul (g.l1Norm_pow_le_of_ne_zero h1)
                  (h.l1Norm_pow_le_of_ne_zero h2) (l1Norm_nonneg _) (by positivity))
          refine (l1Norm_mul_le _ _).trans ?_
          rw [l1Norm_C]
          exact mul_le_mul (p.le_supNorm _) hkl (l1Norm_nonneg _) p.supNorm_nonneg
    _ ≤ p.supNorm * (g.l1Norm + h.l1Norm) ^ n := by
        -- Each term `‖g‖₁ ^ k ‖h‖₁ ^ (n - k)` occurs in the binomial expansion.
        rw [← Finset.mul_sum, add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) p.supNorm_nonneg
        have h1 : (1 : ℝ) ≤ n.choose k := by
          exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        exact le_mul_of_one_le_right (by positivity) h1

/-- Embedding a polynomial as a polynomial in the variable `Xᵢ` of a multivariate polynomial ring
preserves its coefficient l¹-norm. -/
@[simp]
theorem l1Norm_toMvPolynomial {σ : Type*} (i : σ) (p : A[X]) :
    (p.toMvPolynomial i).l1Norm = p.l1Norm := by
  -- Both sums run over the supports of the coefficient vectors, which the placement reindexes
  -- along `Finsupp.single i`.
  rw [MvPolynomial.l1Norm_def, l1Norm_eq_sum_support, Polynomial.support,
    ← MvPolynomial.finsupp_support_eq_support, coeff_toMvPolynomial_eq_embDomain,
    Finsupp.support_embDomain, Finset.sum_map]
  simp only [Finsupp.embDomain_apply_self]

end CommRing

end Polynomial

/-- If the coefficients of `f` below degree `N` have norm at most `M`, then the truncation of `f`
below degree `N` has coefficient l¹-norm at most `N M`. -/
theorem PowerSeries.l1Norm_trunc_le {R : Type*} [SeminormedRing R] {f : PowerSeries R} {N : ℕ}
    {M : ℝ} (hM : ∀ p < N, ‖coeff p f‖ ≤ M) : (trunc N f).l1Norm ≤ N * M := by
  rw [Polynomial.l1Norm_eq_sum_of_support_subset (s := Finset.range N)]
  · refine (Finset.sum_le_card_nsmul _ _ M fun p hp ↦ ?_).trans_eq (by simp)
    rw [coeff_trunc, ite_eq_left (Finset.mem_range.1 hp)]
    exact hM p (Finset.mem_range.1 hp)
  · intro p hp
    by_contra h
    simp [coeff_trunc, Finset.mem_range.not.1 h] at hp
