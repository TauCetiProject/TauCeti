/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Basic coefficient sup-norm estimates

This file collects elementary properties and product estimates for Mathlib's coefficient sup norm
`Polynomial.supNorm`:

* Coefficientwise characterization (`Polynomial.supNorm_le_iff`) and identification with
  `Polynomial.gaussNorm v 1` for any function `v` agreeing with the norm
  (`Polynomial.supNorm_eq_gaussNorm`).
* Invariance under norm-preserving coefficient maps (`Polynomial.supNorm_map`), polynomial
  reversal (`Polynomial.supNorm_reverse`), negation (`Polynomial.supNorm_neg`), and subtraction
  swap (`Polynomial.supNorm_sub_comm`), and scaling under constant multiplication when the
  coefficient norm is multiplicative (`Polynomial.supNorm_mul_C`).
* Lower bounds and degree rigidity: `1 ≤ q.supNorm` for monic polynomials
  (`Polynomial.Monic.one_le_supNorm`), `1 ≤ p.supNorm` for nonzero integer polynomials
  (`Polynomial.one_le_supNorm_of_ne_zero_int`), and equal degrees for monic polynomials at
  sup-norm distance less than `1` (`Polynomial.Monic.natDegree_eq_of_supNorm_sub_lt_one`).
* Product bounds: each coefficient of a finite product is bounded by its binomial weight in the
  sum of the degrees times the product of the coefficient sup norms
  (`Polynomial.norm_coeff_prod_le_choose_mul_prod_supNorm`), yielding the middle-binomial bound
  (`Polynomial.supNorm_prod_le_choose_mul_prod_supNorm`) and, without zero divisors, the factor
  `2 ^ d` where `d` is the degree of the product
  (`Polynomial.supNorm_prod_le_two_pow_mul_prod_supNorm`). These include zero factors and empty
  products.

## References

* Xiaorun Wu, *Diophantine geometry, week 08: arithmetic heights* (2023), Lemma 3.6.
-/

public section

namespace Polynomial

/-! ### Characterizations and basic properties -/

section Basic

variable {R : Type*} [SeminormedRing R]

/-- `p.supNorm ≤ η` if and only if every coefficient of `p` has norm at most `η`. -/
theorem supNorm_le_iff {p : R[X]} {η : ℝ} :
    p.supNorm ≤ η ↔ ∀ i : ℕ, ‖p.coeff i‖ ≤ η := by
  refine ⟨fun h i ↦ (p.le_supNorm i).trans h, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := p.exists_eq_supNorm
  exact hi.trans_le (h i)

/-- If `v : R → ℝ` agrees with the norm on `R`, then `p.supNorm` equals `p.gaussNorm v 1`. -/
theorem supNorm_eq_gaussNorm {F : Type*} [FunLike F R ℝ] (v : F)
    (hv : ∀ x : R, v x = ‖x‖) (p : R[X]) : p.supNorm = p.gaussNorm v 1 := by
  rw [supNorm_def', gaussNorm]
  split_ifs with hp
  · exact Finset.sup'_congr hp rfl fun i _ ↦ by simp [hv]
  · rfl

/-- A norm-preserving ring homomorphism preserves the coefficient sup norm. -/
@[simp]
theorem supNorm_map {S : Type*} [SeminormedRing S]
    (p : R[X]) (f : R →+* S) [RingHomIsometric f] :
    (p.map f).supNorm = p.supNorm := by
  simp only [supNorm_eq_iSup, coeff_map, RingHomIsometric.norm_map]

/-- Reversing a polynomial preserves its coefficient sup norm. -/
@[simp]
theorem supNorm_reverse (p : R[X]) : p.reverse.supNorm = p.supNorm :=
  le_antisymm
    (supNorm_le_iff.2 fun i ↦ by rw [coeff_reverse]; exact p.le_supNorm _)
    (supNorm_le_iff.2 fun i ↦ by
      simpa only [coeff_reverse, revAt_invol] using p.reverse.le_supNorm (revAt p.natDegree i))

/-- Negating a polynomial preserves its coefficient sup norm. -/
@[simp]
theorem supNorm_neg (p : R[X]) : (-p).supNorm = p.supNorm := by
  simp only [supNorm_eq_iSup, coeff_neg, norm_neg]

/-- The coefficient sup norm of a difference is symmetric in the two polynomials. -/
theorem supNorm_sub_comm (p q : R[X]) : (p - q).supNorm = (q - p).supNorm := by
  rw [← neg_sub, supNorm_neg]

/-- Multiplication by a constant scales the coefficient sup norm when the
coefficient norm is multiplicative. -/
@[simp]
theorem supNorm_mul_C [NormMulClass R] (p : R[X]) (a : R) :
    (p * C a).supNorm = p.supNorm * ‖a‖ := by
  refine le_antisymm (supNorm_le_iff.2 fun i ↦ ?_) ?_
  · rw [coeff_mul_C, norm_mul]
    exact mul_le_mul_of_nonneg_right (p.le_supNorm i) (norm_nonneg a)
  · obtain ⟨i, hi⟩ := p.exists_eq_supNorm
    simpa only [coeff_mul_C, norm_mul, ← hi] using (p * C a).le_supNorm i

end Basic

/-! ### Lower bounds -/

/-- Every monic polynomial over a seminormed ring with `‖1‖ = 1` has `1 ≤ q.supNorm`. -/
theorem Monic.one_le_supNorm {R : Type*} [SeminormedRing R] [NormOneClass R] {q : R[X]}
    (hq : q.Monic) : 1 ≤ q.supNorm := by
  simpa [hq.coeff_natDegree] using q.le_supNorm q.natDegree

/-- Two monic polynomials over a seminormed ring with `‖1‖ = 1` whose difference has coefficient
sup norm strictly less than `1` have the same degree. -/
theorem Monic.natDegree_eq_of_supNorm_sub_lt_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    {p q : R[X]} (hp : p.Monic) (hq : q.Monic) (h : (p - q).supNorm < 1) :
    p.natDegree = q.natDegree := by
  by_contra hne
  wlog hlt : p.natDegree < q.natDegree generalizing p q
  · exact this hq hp (supNorm_sub_comm p q ▸ h) (Ne.symm hne) (by omega)
  have h1 : (1 : ℝ) ≤ (p - q).supNorm := by
    simpa [coeff_eq_zero_of_natDegree_lt hlt, hq.coeff_natDegree] using
      (p - q).le_supNorm q.natDegree
  exact h.not_ge h1

/-- A nonzero integer polynomial has coefficient sup norm at least `1`. -/
theorem one_le_supNorm_of_ne_zero_int {p : ℤ[X]} (hp : p ≠ 0) : 1 ≤ p.supNorm := by
  have hlc : (1 : ℝ) ≤ ‖p.leadingCoeff‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  exact hlc.trans (p.le_supNorm p.natDegree)

/-! ### Product bounds -/

/-- A coefficient is bounded by its binomial weight times the coefficient sup norm. -/
theorem norm_coeff_le_choose_mul_supNorm {R : Type*} [SeminormedRing R]
    (p : R[X]) (k : ℕ) :
    ‖p.coeff k‖ ≤ (p.natDegree.choose k : ℝ) * p.supNorm := by
  by_cases hk : k ≤ p.natDegree
  · exact (p.le_supNorm k).trans (le_mul_of_one_le_left p.supNorm_nonneg
      (by exact_mod_cast Nat.choose_pos hk))
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),
      Nat.choose_eq_zero_of_lt (by omega : p.natDegree < k)]

section Prod

variable {R ι : Type*} [SeminormedCommRing R] [NormOneClass R]

/-- Each coefficient of a finite product is bounded by a binomial coefficient of the
sum of the degrees times the product of the coefficient sup norms. -/
theorem norm_coeff_prod_le_choose_mul_prod_supNorm (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    ‖(∏ i ∈ s, f i).coeff k‖ ≤
      ((∑ i ∈ s, (f i).natDegree).choose k : ℝ) * ∏ i ∈ s, (f i).supNorm := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, coeff_mul, Finset.sum_insert hi,
      Finset.prod_insert hi, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
    calc
      ‖(f i).coeff ij.1 * (∏ j ∈ s, f j).coeff ij.2‖ ≤
          ‖(f i).coeff ij.1‖ * ‖(∏ j ∈ s, f j).coeff ij.2‖ := norm_mul_le _ _
      _ ≤ ((f i).natDegree.choose ij.1 : ℝ) * (f i).supNorm *
          (((∑ j ∈ s, (f j).natDegree).choose ij.2 : ℝ) *
            ∏ j ∈ s, (f j).supNorm) :=
        mul_le_mul (norm_coeff_le_choose_mul_supNorm _ _) (ih _)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (f i).supNorm_nonneg)
      _ = _ := by push_cast; ring

/-- The coefficient sup norm of a finite product is at most the largest binomial
coefficient of the sum of the degrees times the product of the sup norms. -/
theorem supNorm_prod_le_choose_mul_prod_supNorm (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).supNorm ≤
      ((∑ i ∈ s, (f i).natDegree).choose ((∑ i ∈ s, (f i).natDegree) / 2) : ℝ) *
        ∏ i ∈ s, (f i).supNorm :=
  supNorm_le_iff.2 fun k ↦ (norm_coeff_prod_le_choose_mul_prod_supNorm s f k).trans <|
    mul_le_mul_of_nonneg_right (mod_cast Nat.choose_le_middle k _)
      (Finset.prod_nonneg fun i _ ↦ (f i).supNorm_nonneg)

/-- The coefficient sup norm of a product of polynomials over a seminormed commutative ring with
`‖1‖ = 1` and no zero divisors is at most `2 ^ d` times the product of the coefficient sup norms,
where `d` is the degree of the product. -/
theorem supNorm_prod_le_two_pow_mul_prod_supNorm [NoZeroDivisors R]
    (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).supNorm ≤
      2 ^ (∏ i ∈ s, f i).natDegree * ∏ i ∈ s, (f i).supNorm := by
  classical
  by_cases hne : ∀ i ∈ s, f i ≠ 0
  · rw [natDegree_prod s f hne]
    exact (supNorm_prod_le_choose_mul_prod_supNorm s f).trans <|
      mul_le_mul_of_nonneg_right (mod_cast Nat.choose_le_two_pow _ _)
        (Finset.prod_nonneg fun i _ ↦ (f i).supNorm_nonneg)
  · push Not at hne
    obtain ⟨i, hi, hzero⟩ := hne
    simp [Finset.prod_eq_zero hi hzero, Finset.prod_nonneg fun j _ ↦ (f j).supNorm_nonneg]

end Prod

end Polynomial
