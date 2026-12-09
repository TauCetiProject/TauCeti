/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Nat.Choose.Bounds
public import TauCeti.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic coefficient sup-norm estimates

Reversal and norm-preserving maps of coefficients preserve the coefficient sup norm.
Multiplication by a constant scales it when the coefficient norm is multiplicative.

A coefficient of a finite product is bounded by its binomial weight in the sum of
the degrees times the product of the coefficient sup norms. Consequently the sup
norm of the product is bounded by the middle binomial coefficient. Over a domain
this gives a factor of at most `2 ^ d`, where `d` is the degree of the product.

These estimates control growth of coefficients under polynomial multiplication.
They include zero factors and empty products, and use Mathlib's `Polynomial.supNorm`.
Over `ℤ`, every nonzero polynomial has coefficient sup norm at least `1`
(`Polynomial.one_le_supNorm_of_ne_zero_int`). The file also records the coefficientwise
characterisation (`Polynomial.supNorm_le_iff`), the lower bound `1 ≤ q.supNorm` for monic
polynomials (`Polynomial.one_le_supNorm_of_monic`), and the identification
`p.supNorm = p.gaussNorm v 1` for any function `v` agreeing with the norm
(`Polynomial.supNorm_eq_gaussNorm`).

## References

* Xiaorun Wu, *Diophantine geometry, week 08: arithmetic heights* (2023), Lemma 3.6.
-/

public section

namespace Polynomial

/-- A norm-preserving ring homomorphism preserves the coefficient sup norm. -/
@[simp]
theorem supNorm_map {R S : Type*} [SeminormedRing R] [SeminormedRing S]
    (p : R[X]) (f : R →+* S) [RingHomIsometric f] :
    (p.map f).supNorm = p.supNorm := by
  simp only [supNorm_eq_iSup, coeff_map, RingHomIsometric.norm_map]

/-- Reversing a polynomial preserves its coefficient sup norm. -/
@[simp]
theorem supNorm_reverse {R : Type*} [SeminormedRing R] (p : R[X]) :
    p.reverse.supNorm = p.supNorm := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := p.reverse.exists_eq_supNorm
    rw [hi, coeff_reverse]
    exact p.le_supNorm _
  · obtain ⟨i, hi⟩ := p.exists_eq_supNorm
    rw [hi]
    simpa only [coeff_reverse, revAt_invol] using p.reverse.le_supNorm (revAt p.natDegree i)

/-- A coefficient is bounded by its binomial weight times the coefficient sup norm. -/
theorem norm_coeff_le_choose_mul_supNorm {A : Type*} [SeminormedRing A]
    (p : A[X]) (k : ℕ) :
    ‖p.coeff k‖ ≤ (p.natDegree.choose k : ℝ) * p.supNorm := by
  by_cases hk : k ≤ p.natDegree
  · exact (p.le_supNorm k).trans (le_mul_of_one_le_left p.supNorm_nonneg
      (by exact_mod_cast Nat.choose_pos hk))
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),
      Nat.choose_eq_zero_of_lt (by omega : p.natDegree < k)]

/-- Each coefficient of a finite product is bounded by a binomial coefficient of the
sum of the degrees times the product of the coefficient sup norms. -/
theorem norm_coeff_prod_le_choose_mul_prod_supNorm
    {A ι : Type*} [SeminormedCommRing A] [NormOneClass A]
    (s : Finset ι) (f : ι → A[X]) (k : ℕ) :
    ‖(∏ i ∈ s, f i).coeff k‖ ≤
      ((∑ i ∈ s, (f i).natDegree).choose k : ℝ) * ∏ i ∈ s, (f i).supNorm := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Polynomial.coeff_mul, Finset.sum_insert hi,
      Finset.prod_insert hi, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
    calc
      ‖(f i).coeff ij.1 * (∏ j ∈ s, f j).coeff ij.2‖ ≤
          ‖(f i).coeff ij.1‖ * ‖(∏ j ∈ s, f j).coeff ij.2‖ := norm_mul_le _ _
      _ ≤ ((f i).natDegree.choose ij.1 : ℝ) * (f i).supNorm *
          (((∑ j ∈ s, (f j).natDegree).choose ij.2 : ℝ) *
            ∏ j ∈ s, (f j).supNorm) := by
        exact mul_le_mul (Polynomial.norm_coeff_le_choose_mul_supNorm _ _) (ih _)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (f i).supNorm_nonneg)
      _ = _ := by push_cast; ring

/-- The coefficient sup norm of a finite product is at most the largest binomial
coefficient of the sum of the degrees times the product of the sup norms. -/
theorem supNorm_prod_le_choose_mul_prod_supNorm
    {A ι : Type*} [SeminormedCommRing A] [NormOneClass A]
    (s : Finset ι) (f : ι → A[X]) :
    (∏ i ∈ s, f i).supNorm ≤
      ((∑ i ∈ s, (f i).natDegree).choose ((∑ i ∈ s, (f i).natDegree) / 2) : ℝ) *
        ∏ i ∈ s, (f i).supNorm := by
  obtain ⟨k, hk⟩ := (∏ i ∈ s, f i).exists_eq_supNorm
  rw [hk]
  refine (Polynomial.norm_coeff_prod_le_choose_mul_prod_supNorm s f k).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ (f i).supNorm_nonneg)
  exact_mod_cast Nat.choose_le_middle k (∑ i ∈ s, (f i).natDegree)

/-- The coefficient sup norm of a product of polynomials over a seminormed
commutative domain is at most `2^d` times the product of the coefficient sup norms,
where `d` is the degree of the product. -/
theorem supNorm_prod_le_two_pow_mul_prod_supNorm
    {A ι : Type*} [SeminormedCommRing A] [NormOneClass A] [IsDomain A]
    (s : Finset ι) (f : ι → A[X]) :
    (∏ i ∈ s, f i).supNorm ≤
      2 ^ (∏ i ∈ s, f i).natDegree * ∏ i ∈ s, (f i).supNorm := by
  classical
  by_cases hz : ∃ i ∈ s, f i = 0
  · obtain ⟨i, hi, hzero⟩ := hz
    have hp : ∏ i ∈ s, f i = 0 := Finset.prod_eq_zero hi hzero
    have hn : ∏ i ∈ s, (f i).supNorm = 0 :=
      Finset.prod_eq_zero hi (by simp [hzero])
    simp [hp, hn]
  · have hne : ∀ i ∈ s, f i ≠ 0 := by simpa using hz
    rw [Polynomial.natDegree_prod s f hne]
    refine (Polynomial.supNorm_prod_le_choose_mul_prod_supNorm s f).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun i _ ↦ (f i).supNorm_nonneg)
    exact_mod_cast Nat.choose_le_two_pow _ _

/-- Multiplication by a constant scales the coefficient sup norm when the
coefficient norm is multiplicative. -/
@[simp]
theorem supNorm_mul_C {A : Type*} [SeminormedRing A] [NormMulClass A]
    (p : A[X]) (a : A) : (p * C a).supNorm = p.supNorm * ‖a‖ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (p * C a).exists_eq_supNorm
    rw [hi, coeff_mul_C, norm_mul]
    exact mul_le_mul_of_nonneg_right (p.le_supNorm i) (norm_nonneg a)
  · obtain ⟨i, hi⟩ := p.exists_eq_supNorm
    simpa only [coeff_mul_C, norm_mul, ← hi] using (p * C a).le_supNorm i

/-- A nonzero integer polynomial has coefficient sup norm at least `1`, since its leading
coefficient is a nonzero integer. -/
theorem one_le_supNorm_of_ne_zero_int {p : ℤ[X]} (hp : p ≠ 0) : 1 ≤ p.supNorm := by
  have hlc : (1 : ℝ) ≤ ‖p.leadingCoeff‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  exact hlc.trans (p.le_supNorm p.natDegree)

/-- `p.supNorm ≤ η` if and only if every coefficient of `p` has norm at most `η`. -/
theorem supNorm_le_iff {R : Type*} [SeminormedRing R] {p : R[X]} {η : ℝ} :
    p.supNorm ≤ η ↔ ∀ i : ℕ, ‖p.coeff i‖ ≤ η := by
  refine ⟨fun h i ↦ (p.le_supNorm i).trans h, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := p.exists_eq_supNorm
  exact hi.trans_le (h i)

/-- Every monic polynomial over a seminormed ring with `‖1‖ = 1` has `1 ≤ q.supNorm`. -/
theorem one_le_supNorm_of_monic {R : Type*} [SeminormedRing R] [NormOneClass R] {q : R[X]}
    (hq : q.Monic) : 1 ≤ q.supNorm := by
  simpa [hq.coeff_natDegree] using q.le_supNorm q.natDegree

/-- If `v : R → ℝ` agrees with the norm on `R`, then `p.supNorm` equals `p.gaussNorm v 1`. -/
theorem supNorm_eq_gaussNorm {R F : Type*} [SeminormedRing R] [FunLike F R ℝ] (v : F)
    (hv : ∀ x : R, v x = ‖x‖) (p : R[X]) : p.supNorm = p.gaussNorm v 1 := by
  rw [supNorm_def', gaussNorm]
  split_ifs with hp
  · refine Finset.sup'_congr hp rfl fun i _ ↦ ?_
    simp [hv]
  · rfl

end Polynomial
