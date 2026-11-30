/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative semidefiniteness from a positive null vector

Let `A` be a square matrix over a linearly ordered commutative ring whose off-diagonal entries
are nonnegative, and suppose that `A` kills a vector `m` with strictly positive entries on both
sides (for a symmetric matrix, `A m = 0` suffices). Then the quadratic form of `A` is negative
semidefinite, and when the positive-entry graph of `A` is connected it vanishes exactly on the
vectors `x` proportional to `m`, that is, with `mⱼ xᵢ = mᵢ xⱼ` for all `i` and `j`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)).

The intersection matrix of the special fibre of a regular model of a curve over a discrete
valuation ring has this shape, with `m` the vector of multiplicities of the components. The
statement is the source of the negative definiteness of the intersection form on vectors
supported on a proper subset of the components, which drives the classification of
configurations of components.

The proof is the first proof of the Stacks Project: for `x = (mᵢ yᵢ)ᵢ`, the relations
`A m = 0` and `mᵀ A = 0` turn the quadratic form into
`2 xᵀ A x = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`, in which every term with `i ≠ j` is nonnegative and
every term with `i = j` vanishes. Over a ring, an arbitrary vector `x` is not of this form, but
its multiple by `∏ₖ mₖ` is.

## Main results

* `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum`: the identity above.
* `Matrix.dotProduct_mulVec_nonpos_of_mulVec_eq_zero`: the quadratic form is negative
  semidefinite.
* `Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero`: under connectedness, its isotropic
  vectors are exactly the vectors proportional to `m`.
-/

public section

namespace Matrix

open Finset

variable {C K : Type*} [Fintype C]

/-- If a matrix `A` over a commutative ring kills a vector `m` on both sides, then its quadratic
form at the vector `m * y = (mᵢ yᵢ)ᵢ` is given by
`2 (m * y)ᵀ A (m * y) = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`. -/
theorem two_mul_dotProduct_mulVec_eq_neg_sum [CommRing K] {A : Matrix C C K} {m : C → K}
    (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (y : C → K) :
    2 * ((m * y) ⬝ᵥ A *ᵥ (m * y)) = -∑ i, ∑ j, A i j * m i * m j * (y i - y j) ^ 2 := by
  have hrow (i : C) : ∑ j, A i j * m j = 0 := by
    simpa [mulVec, dotProduct] using congrFun hAm i
  have hcol (j : C) : ∑ i, m i * A i j = 0 := by
    simpa [vecMul, dotProduct] using congrFun hmA j
  have hterm (i j : C) : A i j * m i * m j * (y i - y j) ^ 2 =
      m i * y i ^ 2 * (A i j * m j) + m j * y j ^ 2 * (m i * A i j) -
        2 * (m i * y i * (A i j * (m j * y j))) := by
    ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, hrow]
  rw [sum_comm (f := fun i j ↦ m j * y j ^ 2 * (m i * A i j))]
  simp_rw [← mul_sum, hcol]
  simp [mulVec, dotProduct, mul_sum]

omit [Fintype C] in
/-- The summands of `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum` are nonnegative when the
off-diagonal entries of `A` and the entries of `m` are nonnegative. -/
private lemma mul_sq_sub_nonneg [Ring K] [LinearOrder K] [IsOrderedRing K]
    {A : Matrix C C K} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    {m : C → K} (hm : ∀ i, 0 ≤ m i) (y : C → K) (i j : C) :
    0 ≤ A i j * m i * m j * (y i - y j) ^ 2 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hnonneg i j hij) (hm i)) (hm j)) (sq_nonneg _)

/-- Multiplying a vector `x` by `∏ₖ mₖ` puts it in the form `m * y` of
`Matrix.two_mul_dotProduct_mulVec_eq_neg_sum`, with `yᵢ = xᵢ ∏_{k ≠ i} mₖ`. -/
private lemma prod_smul_eq_mul [CommMonoid K] [DecidableEq C] (m x : C → K) :
    (∏ k, m k) • x = m * fun i ↦ x i * ∏ k ∈ univ.erase i, m k := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, ← mul_prod_erase univ m (mem_univ i),
    mul_assoc, mul_comm (∏ k ∈ univ.erase i, m k)]

/-- The identity `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum` at an arbitrary vector `x`: if a
matrix `A` over a commutative ring kills `m` on both sides, then `(∏ₖ mₖ) • x = m * y` for some
`y` with `2 (∏ₖ mₖ)² xᵀ A x = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`. -/
private lemma exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum [CommRing K]
    {A : Matrix C C K} {m : C → K} (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    ∃ y, (∏ k, m k) • x = m * y ∧
      2 * ((∏ k, m k) ^ 2 * (x ⬝ᵥ A *ᵥ x)) = -∑ i, ∑ j, A i j * m i * m j * (y i - y j) ^ 2 := by
  classical
  refine ⟨_, prod_smul_eq_mul m x, ?_⟩
  rw [← two_mul_dotProduct_mulVec_eq_neg_sum hAm hmA, ← prod_smul_eq_mul, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The quadratic form of a matrix over a linearly ordered commutative ring with nonnegative
off-diagonal entries is negative semidefinite as soon as the matrix kills a vector with positive
entries on both sides ([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_mulVec_nonpos_of_mulVec_eq_zero {A : Matrix C C K}
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j) {m : C → K} (hm : ∀ i, 0 < m i)
    (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    x ⬝ᵥ A *ᵥ x ≤ 0 := by
  obtain ⟨y, -, h⟩ := exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum hAm hmA x
  have hsum : 0 ≤ ∑ i, ∑ j, A i j * m i * m j * (y i - y j) ^ 2 :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_sq_sub_nonneg hnonneg (fun i ↦ (hm i).le) y i j
  exact nonpos_of_mul_nonpos_left (by linarith) (pow_pos (prod_pos fun k _ ↦ hm k) 2)

/-- Let `A` be a matrix over a linearly ordered commutative ring with nonnegative off-diagonal
entries and connected positive-entry graph, killing a vector `m` with positive entries on both
sides. Then its quadratic form vanishes exactly at the vectors `x` proportional to `m`, that is,
with `mⱼ xᵢ = mᵢ xⱼ` for all `i` and `j`; over a field, these are the multiples of `m`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero {A : Matrix C C K}
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → K} (hm : ∀ i, 0 < m i) (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    x ⬝ᵥ A *ᵥ x = 0 ↔ ∀ i j, m j * x i = m i * x j := by
  classical
  constructor
  · intro hx
    obtain ⟨y, hPx, h⟩ := exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum hAm hmA x
    rw [hx, mul_zero, mul_zero, zero_eq_neg] at h
    -- Every summand vanishes, so the entries of `y` agree along each edge of the graph.
    have hnonneg' := mul_sq_sub_nonneg hnonneg (fun i ↦ (hm i).le) y
    have hzero (i j : C) : A i j * m i * m j * (y i - y j) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg' i j).mp
        ((sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hnonneg' i j).mp h i
          (mem_univ i)) j (mem_univ j)
    have hedge {i j : C} (hij : i ≠ j ∧ 0 < A i j) : y i = y j := by
      simpa [hij.2.ne', (hm i).ne', (hm j).ne', sub_eq_zero] using hzero i j
    intro i j
    have hyij : y i = y j := by
      induction hconnected i j with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hedge hbc)
    refine mul_left_cancel₀ (prod_pos fun k (_ : k ∈ univ) ↦ hm k).ne' ?_
    have hi := congrFun hPx i
    have hj := congrFun hPx j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at hi hj
    linear_combination m j * hi - m i * hj + m i * m j * hyij
  · intro h
    rcases isEmpty_or_nonempty C with hC | ⟨⟨i₀⟩⟩
    · simp [dotProduct]
    have hx : m i₀ • x = x i₀ • m := funext fun j ↦ by
      simpa [mul_comm] using h j i₀
    have h₀ : m i₀ * (m i₀ * (x ⬝ᵥ A *ᵥ x)) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← smul_dotProduct, ← mulVec_smul, hx,
        mulVec_smul, hAm, smul_zero, dotProduct_zero]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (hm i₀).ne')).resolve_left
      (hm i₀).ne'

end Matrix
