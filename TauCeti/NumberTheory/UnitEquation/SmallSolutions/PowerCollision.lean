/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.Height.ScalarSum

import TauCeti.Algebra.MvPolynomial.Support
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.NumberTheory.Height.PowerVanishing
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.UnitEquation.SmallSolutions.DeterminantCutoff

/-!
# Powered permutation products of small-height singular matrices

If a singular matrix has nonzero algebraic entries of sufficiently small height, two of its
permutation products have equal factorial powers. Matrices whose rows lie in a common linear
hyperplane are singular, so the collision applies to arrays of small-height points on that
hyperplane. Taking the permutation products as the variables makes the determinant relation
linear. Their affine height is bounded by the sum of the scalar heights of the matrix entries.

This is the determinant step of Bombieri and Zannier, *Algebraic points on subvarieties of
G_m^n*, International Mathematics Research Notices 1995, Theorem 1. The quantitative small-point
application is Evertse, Schlickewei and Schmidt, *Linear equations in variables which lie in a
multiplicative group*, Annals of Mathematics 155 (2002), Proposition 11.1.
-/

open Finset Height MvPolynomial TauCeti

namespace Matrix

variable {ι F : Type*} [Fintype ι] [Field F] [CharZero F]

private theorem absoluteLogHeightAff_perm_prod_le {k : ℕ} (A : Matrix ι ι F)
    (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (σ : Fin k → Equiv.Perm ι) :
    absoluteLogHeightAff (fun j ↦ ∏ i, A i (σ j i)) ≤ ∑ i, scalarSumHeight (A i) := by
  obtain ⟨K, _, a, ha⟩ := exists_numberField_comp (x := Function.uncurry A)
    (fun ij ↦ hA ij.1 ij.2)
  let B : ι → ι → K := Function.curry a
  have hB (i : ι) : A i = algebraMap K F ∘ B i :=
    funext fun j ↦ (congrFun ha (i, j)).symm
  have hprod : (fun j ↦ ∏ i, A i (σ j i)) = algebraMap K F ∘ (fun j ↦ ∏ i, B i (σ j i)) := by
    funext j
    simp [hB]
  rw [hprod, absoluteLogHeightAff_comp, absoluteLogHeightAff_eq]
  simp only [hB, scalarSumHeight_comp, scalarSumHeight_eq_div, ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let rows (i : ι) (j : Option ι) : K := j.elim 1 (B i)
  let select (j : Fin (k + 1)) (i : ι) : Option ι :=
    Fin.cases none (fun l ↦ some (σ l i)) j
  have hrows (i : ι) : rows i ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)
  have hselect : (Fin.cons 1 (fun j ↦ ∏ i, B i (σ j i)) : Fin (k + 1) → K) =
      (fun J : ι → Option ι ↦ ∏ i, rows i (J i)) ∘ select := by
    ext j
    cases j using Fin.cases <;> simp [rows, select]
  rw [hselect]
  apply (logHeight_comp_le _ _).trans
  rw [logHeight_fun_prod_eq hrows]
  refine sum_le_sum fun i _ ↦ (logHeight_le_sum_logHeight₁ (rows i)).trans_eq ?_
  simp [rows, Fintype.sum_option]

private theorem l1Norm_sum_sign_monomial_le [DecidableEq ι] {k : ℕ}
    (e : Fin k ≃ Equiv.Perm ι) :
    (∑ j, monomial (Finsupp.single j 1) ((Equiv.Perm.sign (e j) : ℤ))).l1Norm ≤ k := by
  refine (l1Norm_sum_le _ _).trans_eq ?_
  calc
    _ = ∑ _j : Fin k, (1 : ℝ) := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [l1Norm_monomial]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (e j)) with h | h <;> simp [h]
    _ = k := by simp

/-- For a singular square matrix with nonzero algebraic entries of sufficiently small total
scalar height, two distinct permutations give products with equal `N!`-th powers. The threshold
depends on the matrix size and the factorial cutoff `N`. -/
public theorem exists_ne_perm_prod_pow_eq_of_small_height_det_eq_zero [DecidableEq ι]
    (A : Matrix ι ι F) (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (hA₀ : ∀ i j, A i j ≠ 0)
    (hdet : A.det = 0) (N : ℕ)
    (hsmall : Real.log ((Fintype.card ι).factorial : ℝ) +
      (N.factorial * (Fintype.card ι).factorial + 1 : ℕ) * (∑ i, scalarSumHeight (A i)) <
        Real.log (N + 1 : ℝ)) :
    ∃ σ τ : Equiv.Perm ι, σ ≠ τ ∧
      (∏ i, A i (σ i)) ^ N.factorial = (∏ i, A i (τ i)) ^ N.factorial := by
  classical
  let k := Fintype.card (Equiv.Perm ι)
  let e : Fin k ≃ Equiv.Perm ι := (Fintype.equivFin _).symm
  let c (j : Fin k) : ℤ := Equiv.Perm.sign (e j)
  let x (j : Fin k) : F := ∏ i, A i (e j i)
  -- Use a separate variable for each permutation product, so the determinant relation is linear.
  let P : MvPolynomial (Fin k) ℤ := ∑ j, monomial (Finsupp.single j 1) (c j)
  have hk : k = (Fintype.card ι).factorial := Fintype.card_perm
  have hP : P ≠ 0 := by
    intro h
    have hz := congrArg (fun Q ↦ Q.coeff (Finsupp.single (e.symm 1) 1)) h
    simp [P, Finsupp.single_eq_single_iff, c] at hz
  have hlen : P.l1Norm ≤ k := l1Norm_sum_sign_monomial_le e
  have hdeg : P.totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun j _ ↦ ?_
    simpa using totalDegree_monomial_le (Finsupp.single j 1) (c j)
  have hzero : aeval x P = 0 := by
    rw [← det_transpose A, det_apply'] at hdet
    simpa [P, x, c, aeval_monomial] using
      (e.sum_comp (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, A i (σ i))).trans hdet
  have hPa (j : Fin k) : IsAlgebraic ℚ (x j) :=
    (IsIntegral.prod _ fun i _ ↦ (hA i (e j i)).isIntegral).isAlgebraic
  have hthreshold : Real.log (∑ s ∈ P.support, |(P.coeff s : ℝ)|) +
      (N.factorial * P.support.card + 1 : ℕ) * P.totalDegree * absoluteLogHeightAff x <
        Real.log (N + 1 : ℝ) := by
    rw [← l1Norm_eq_sum_abs_coeff]
    have hlenpos : 0 < P.l1Norm :=
      lt_of_le_of_ne (l1Norm_nonneg P) (Ne.symm (hP ∘ (l1Norm_eq_zero_iff P).mp))
    have hsupp : P.support.card ≤ k := by
      simpa using card_support_sum_monomial_le univ (fun j ↦ Finsupp.single j 1) c
    have hx := absoluteLogHeightAff_perm_prod_le A hA e
    refine lt_of_le_of_lt ?_ (hk ▸ hsmall)
    refine add_le_add (Real.log_le_log hlenpos hlen)
      (mul_le_mul ?_ hx (absoluteLogHeightAff_nonneg x) (by positivity))
    exact_mod_cast
      (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsupp) 1) hdeg).trans_eq
        (Nat.mul_one _)
  obtain ⟨a, ha, b, hb, hab, hpow⟩ := exists_ne_support_monomial_pow_eq_of_small_height hP hPa
    (fun j ↦ prod_ne_zero_iff.mpr fun i _ ↦ hA₀ i (e j i)) hzero N hthreshold
  obtain ⟨i, -, rfl⟩ := mem_image.mp (support_sum_monomial_subset univ _ _ ha)
  obtain ⟨j, -, rfl⟩ := mem_image.mp (support_sum_monomial_subset univ _ _ hb)
  exact ⟨e i, e j, fun hij ↦ hab (congrArg (fun l ↦ Finsupp.single l 1) (e.injective hij)),
    by simpa [x] using hpow⟩

end Matrix

namespace TauCeti

open Real

/-- A single factorial exponent gives a collision of powered permutation products for singular
matrices of size at most `n + 1` with nonzero algebraic entries and row scalar-sum heights at
most `exp ((4n)^(3n))⁻¹`. The same cutoff gives the product bound for the ratio-cover induction. -/
public theorem exists_factorial_cutoff_for_small_height_perm_products {F : Type*} [Field F]
    [CharZero F] {n : ℕ} (hn : 0 < n) :
    ∃ N : ℕ, 0 < N ∧
      (∀ m ≤ n + 1, ∀ A : Matrix (Fin m) (Fin m) F,
        (∀ i j, IsAlgebraic ℚ (A i j)) → (∀ i j, A i j ≠ 0) → A.det = 0 →
        (∀ i, scalarSumHeight (A i) ≤ (exp ((4 * n : ℝ) ^ (3 * n)))⁻¹) →
        ¬ Function.Injective (fun σ : Equiv.Perm (Fin m) ↦ ∏ i, A i (σ i) ^ N.factorial)) ∧
      ((∏ m ∈ Ico 3 (n + 2), m.factorial ^ 2 * N.factorial : ℕ) : ℝ) ≤
        exp ((4 * n : ℝ) ^ (3 * n)) := by
  obtain ⟨N, hN, hcut, hprod⟩ := exists_factorial_cutoff_for_small_height_determinant hn
  refine ⟨N, hN, ?_, hprod⟩
  intro m hm A hA hA₀ hdet hheight hinj
  have hsum : (∑ i, scalarSumHeight (A i)) ≤ (m : ℝ) * (exp ((4 * n : ℝ) ^ (3 * n)))⁻¹ :=
    (sum_le_sum fun i _ ↦ hheight i).trans_eq (by simp [nsmul_eq_mul])
  have hsize : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast (pow_two m ▸ Nat.le_mul_self m)
  obtain ⟨σ, τ, hne, heq⟩ := A.exists_ne_perm_prod_pow_eq_of_small_height_det_eq_zero hA hA₀ hdet N
    (by
      simp only [Fintype.card_fin]
      refine lt_of_le_of_lt ?_ (hcut m hm)
      rw [mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_right hsize (by positivity))) (Nat.cast_nonneg _)) _)
  exact hne (hinj (by simpa only [prod_pow] using heq))

end TauCeti
