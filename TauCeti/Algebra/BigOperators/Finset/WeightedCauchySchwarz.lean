/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted Cauchy--Schwarz for finite sums

This file records the form of the Cauchy--Schwarz inequality that bounds a weighted first absolute
moment by the square root of the corresponding weighted second moment. It also records the
elementary bound of a quadratic form with a nonnegative symmetric kernel by its row sums, the step
that usually comes after Cauchy--Schwarz in bilinear-sum arguments.

## Main results

* `Finset.weighted_sum_abs_le_sqrt`: the weighted first-moment bound when the weights sum to at
  most one.
* `Finset.sum_mul_sqrt_mul_sqrt_le`: the weighted form `∑ w √f √g ≤ √(∑ w f) √(∑ w g)` of the
  Cauchy--Schwarz inequality for nonnegative weights and functions.
* `Finset.sum_sqrt_le_sqrt_card_mul_sqrt_sum`: the unweighted special case
  `∑ √g ≤ √#s √(∑ g)`.
* `Finset.sum_abs_le_sqrt_card_mul_sqrt_sum_sq` and
  `Finset.sum_sum_abs_le_sqrt_card_mul_sqrt_sum_sum_sq`: the absolute-sum bounds for a finite set
  and for a product of two finite sets.
* `Finset.sum_sum_abs_le_sqrt` and `Finset.sum_abs_le_sqrt`: uniform product and single-set
  Cauchy--Schwarz bounds from a mean-square bound.
* `Finset.sum_sum_mul_mul_le_of_symm`: a quadratic form with a nonnegative symmetric kernel is
  at most the sum of the squares weighted by the row sums of the kernel.
-/

public section

namespace Finset

/-- **Weighted Cauchy--Schwarz.** If nonnegative weights sum to at most one and the weighted
sum of squares of `f` is at most `ε`, then the weighted sum of `|f|` is at most `√ε`. -/
theorem weighted_sum_abs_le_sqrt {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (hε : ∑ i ∈ s, w i * f i ^ 2 ≤ ε) :
    ∑ i ∈ s, w i * |f i| ≤ √ε := by
  have hg : ∀ i ∈ s, 0 ≤ w i * f i ^ 2 :=
    fun i hi => mul_nonneg (hw0 i hi) (sq_nonneg _)
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul s hw0 hg
    fun i _ => (by rw [mul_pow, sq_abs]; ring : _ = _).le).trans ?_
  exact (mul_le_mul hw1 hε (sum_nonneg hg) zero_le_one).trans_eq (one_mul ε)

/-- **Weighted Cauchy--Schwarz with square roots.** For weights `w ≥ 0` and functions `f, g ≥ 0`
on `s`, `∑ i ∈ s, w i √(f i) √(g i) ≤ √(∑ i ∈ s, w i f i) √(∑ i ∈ s, w i g i)`. -/
theorem sum_mul_sqrt_mul_sqrt_le {ι : Type*} (s : Finset ι) {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, w i * (√(f i) * √(g i)) ≤ √(∑ i ∈ s, w i * f i) * √(∑ i ∈ s, w i * g i) := by
  rw [← Real.sqrt_mul (sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hf i hi))]
  refine Real.le_sqrt_of_sq_le (sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi ↦ mul_nonneg (hw i hi) (hf i hi)) (fun i hi ↦ mul_nonneg (hw i hi) (hg i hi))
    fun i hi ↦ le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (hf i hi), Real.sq_sqrt (hg i hi)]
  ring

/-- **Cauchy--Schwarz for square roots.** For `g ≥ 0` on `s`,
`∑ i ∈ s, √(g i) ≤ √#s √(∑ i ∈ s, g i)`. -/
theorem sum_sqrt_le_sqrt_card_mul_sqrt_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, √(g i) ≤ √(#s) * √(∑ i ∈ s, g i) := by
  simpa using s.sum_mul_sqrt_mul_sqrt_le (w := 1) (f := 1) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) hg

/-- The sum of absolute values is at most the Euclidean length times the square root of
the cardinality. -/
theorem sum_abs_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    ∑ i ∈ s, |v i| ≤ √(#s) * √(∑ i ∈ s, v i ^ 2) := by
  simpa only [Real.sqrt_sq_eq_abs] using
    s.sum_sqrt_le_sqrt_card_mul_sqrt_sum (g := fun i ↦ v i ^ 2) (fun _ _ ↦ sq_nonneg _)

/-- The sum of absolute values over a product of finite sets is at most the Euclidean length
of the array times the square root of the product of their cardinalities. -/
theorem sum_sum_abs_le_sqrt_card_mul_sqrt_sum_sum_sq {ι κ : Type*} (s : Finset ι)
    (t : Finset κ) (U : ι → κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, |U i j| ≤ √(#s * #t) * √(∑ i ∈ s, ∑ j ∈ t, U i j ^ 2) := by
  simpa only [card_product, Nat.cast_mul, sum_product] using
    (s ×ˢ t).sum_abs_le_sqrt_card_mul_sqrt_sum_sq (fun ij ↦ U ij.1 ij.2)

/-- **Uniform product Cauchy--Schwarz.** If the average over `s` of `∑ a ∈ t, f i a ^ 2` is at most
`ε`, then `∑ i ∈ s, ∑ a ∈ t, |f i a| ≤ √(#t * ε) * #s`. -/
theorem sum_sum_abs_le_sqrt {ι α : Type*} (s : Finset ι) (t : Finset α) (f : ι → α → ℝ)
    {ε : ℝ} (hε : (∑ i ∈ s, ∑ a ∈ t, f i a ^ 2) / #s ≤ ε) :
    ∑ i ∈ s, ∑ a ∈ t, |f i a| ≤ √(#t * ε) * #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  have hS : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  refine (s.sum_sum_abs_le_sqrt_card_mul_sqrt_sum_sum_sq t f).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((div_le_iff₀ hS).mp hε))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_comm ε, Real.sqrt_mul hS.le, Real.sqrt_mul hS.le,
    mul_mul_mul_comm, Real.mul_self_sqrt hS.le, ← Real.sqrt_mul (Nat.cast_nonneg #t), mul_comm]

/-- **Uniform Cauchy--Schwarz.** If the average over `s` of `f i ^ 2` is at most `ε`, then
`∑ i ∈ s, |f i| ≤ √ε * #s`. -/
theorem sum_abs_le_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {ε : ℝ} (hε : (∑ i ∈ s, f i ^ 2) / #s ≤ ε) :
    ∑ i ∈ s, |f i| ≤ √ε * #s := by
  simpa using s.sum_sum_abs_le_sqrt {()} (fun i _ ↦ f i) (by simpa using hε)

/-- **Quadratic forms with a symmetric kernel.** For a kernel `K` that is nonnegative and symmetric
on `s`, `∑_{i, j} x i x j K i j ≤ ∑_i x i ^ 2 ∑_j K i j`, from
`x i x j ≤ (x i ^ 2 + x j ^ 2) / 2`. -/
theorem sum_sum_mul_mul_le_of_symm {ι : Type*} (s : Finset ι) (x : ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j) (hsymm : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) :
    ∑ i ∈ s, ∑ j ∈ s, x i * x j * K i j ≤ ∑ i ∈ s, x i ^ 2 * ∑ j ∈ s, K i j := by
  have h : 2 * ∑ i ∈ s, ∑ j ∈ s, x i * x j * K i j ≤
      ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 * K i j + x j ^ 2 * K j i) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [← hsymm i hi j hj]
    nlinarith [mul_nonneg (sq_nonneg (x i - x j)) (hK i hi j hj)]
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j ↦ x j ^ 2 * K j i)] at h
  simp only [mul_sum]
  linarith

end Finset
