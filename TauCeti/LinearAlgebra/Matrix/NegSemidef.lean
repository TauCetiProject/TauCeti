/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.LinearAlgebra.Matrix.MulVec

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

Over a noncommutative ring the criterion can fail for coefficients that are not central (see the
section on integer coefficients). For a symmetric integer matrix `A` killing a positive integer
vector `m`, such as the intersection matrix of a special fibre, the same identity holds over every
ring, commutative or not. Negative semidefiniteness then holds over every ring with a linear order
making it an ordered ring (`IsOrderedRing`), and the characterization of the isotropic vectors over
every such ring that is moreover a strict ordered ring (`IsStrictOrderedRing`).

## Main results

* `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum`: the identity above.
* `Matrix.dotProduct_mulVec_nonpos_of_mulVec_eq_zero`: the quadratic form is negative
  semidefinite.
* `Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero`: under connectedness, its isotropic
  vectors are exactly the vectors proportional to `m`.
* `Matrix.two_mul_dotProduct_map_intCast_mulVec_eq_neg_sum`,
  `Matrix.dotProduct_map_intCast_mulVec_nonpos_of_mulVec_eq_zero`,
  `Matrix.dotProduct_map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero`: the same three results for
  a symmetric integer matrix, over a possibly noncommutative ring, linearly ordered as an ordered
  ring for the second and as a strict ordered ring for the third.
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

/-- The identity `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum` at an arbitrary vector `x`: if a
matrix `A` over a commutative ring kills `m` on both sides, then `(∏ₖ mₖ) • x = m * y` for some
`y` with `2 (∏ₖ mₖ)² xᵀ A x = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`. -/
private lemma exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum [CommRing K]
    {A : Matrix C C K} {m : C → K} (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    ∃ y, (∏ k, m k) • x = m * y ∧
      2 * ((∏ k, m k) ^ 2 * (x ⬝ᵥ A *ᵥ x)) = -∑ i, ∑ j, A i j * m i * m j * (y i - y j) ^ 2 := by
  classical
  have hy : (∏ k, m k) • x = m * fun i ↦ (∏ k ∈ univ.erase i, m k) * x i :=
    Fintype.prod_smul_eq_smul_prod_erase_smul m x
  have hscale : ((∏ k, m k) • x) ⬝ᵥ A *ᵥ ((∏ k, m k) • x) = (∏ k, m k) ^ 2 * (x ⬝ᵥ A *ᵥ x) := by
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨_, hy, ?_⟩
  rw [← hscale, hy, two_mul_dotProduct_mulVec_eq_neg_sum hAm hmA]

section OrderedCommRing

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
    have hscale : (m i₀ • x) ⬝ᵥ A *ᵥ (m i₀ • x) = m i₀ ^ 2 * (x ⬝ᵥ A *ᵥ x) := by
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have h₀ : (m i₀ • x) ⬝ᵥ A *ᵥ (m i₀ • x) = 0 := by
      rw [hx, mulVec_smul, hAm, smul_zero, dotProduct_zero]
    rw [hscale] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero 2 (hm i₀).ne')

end OrderedCommRing

section IntCast

/-! ### Integer coefficients

Over a noncommutative ring, the identity behind the criterion needs the coefficients `aᵢⱼ` and
`mᵢ` to commute with the entries of the vector, and it then produces `xᵀ A x + xᵀ Aᵀ x` rather
than `2 xᵀ A x`. Both issues disappear for a symmetric integer matrix killing an integer vector.
Negative semidefiniteness then holds over every ring with a linear order making it an ordered ring
(`IsOrderedRing`), and the characterization of the isotropic vectors over every such ring that is
moreover a strict ordered ring (`IsStrictOrderedRing`), commutative or not.

The coefficients cannot be arbitrary. Let `K` be a noncommutative ring with a linear order making
it a strict ordered ring, such as Hilbert's ordered skew field, and let `t > 0` and `x` in `K` not
commute (if `t` and `x` do not commute, neither do `-t` and `x`, so `t` can be taken positive).
The symmetric matrix `!![-t ^ 2, t; t, -1]` kills `(1, t)` on both sides, yet its quadratic form
at `(2 x, x t + t x)` is `(x t - t x) ^ 2`, which is positive: `x t - t x ≠ 0`, and nonzero squares
are positive in a linearly ordered strict ordered ring. So the commutative-ring results above do
not extend to such rings as stated. -/

variable [Ring K]

/-- If a symmetric integer matrix `A` kills an integer vector `m`, then over any ring, its
quadratic form at the vector `m * y = (mᵢ yᵢ)ᵢ` is given by
`2 (m * y)ᵀ A (m * y) = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`. The integer coefficients commute with the
entries of `y`, which need not commute with each other. -/
theorem two_mul_dotProduct_map_intCast_mulVec_eq_neg_sum {A : Matrix C C ℤ} (hA : A.IsSymm)
    {m : C → ℤ} (hAm : A *ᵥ m = 0) (y : C → K) :
    2 * ((fun i ↦ (m i : K) * y i) ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ fun i ↦ (m i : K) * y i) =
      -∑ i, ∑ j, (A i j : K) * m i * m j * (y i - y j) ^ 2 := by
  set c : C → C → ℤ := fun i j ↦ A i j * m i * m j with hc
  have hc_symm (i j : C) : c j i = c i j := by
    simp only [hc, hA.apply i j]
    ring
  have hrow (i : C) : ∑ j, (c i j : K) = 0 := by
    have h : ∑ j, A i j * m j = 0 := by simpa [mulVec, dotProduct] using congrFun hAm i
    rw [← Int.cast_sum, ← Int.cast_zero (R := K)]
    congr 1
    simp only [hc, mul_right_comm _ (m i), ← sum_mul, h, zero_mul]
  have hcol (j : C) : ∑ i, (c i j : K) = 0 := by
    rw [← hrow j]
    exact sum_congr rfl fun i _ ↦ by rw [hc_symm]
  have hterm (i j : C) : (A i j : K) * m i * m j * (y i - y j) ^ 2 =
      (c i j : K) * (y i * y i) + (c i j : K) * (y j * y j) -
        ((c i j : K) * (y i * y j) + (c j i : K) * (y j * y i)) := by
    rw [hc_symm i j]
    simp only [hc, Int.cast_mul]
    noncomm_ring
  have hquad : (fun i ↦ (m i : K) * y i) ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ
      (fun i ↦ (m i : K) * y i) = ∑ i, ∑ j, (c i j : K) * (y i * y j) := by
    simp only [dotProduct, mulVec, map_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [← zsmul_eq_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hc]
    ring_nf
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ (c i j : K) * (y j * y j)),
    sum_comm (f := fun i j ↦ (c j i : K) * (y j * y i))]
  simp_rw [← sum_mul, hrow, hcol, zero_mul, sum_const_zero, hquad]
  noncomm_ring

/-- The identity `Matrix.two_mul_dotProduct_map_intCast_mulVec_eq_neg_sum` at an arbitrary vector
`x`: if a symmetric integer matrix `A` kills an integer vector `m`, then `(∏ₖ mₖ) • x = m * y` for
some `y` with `2 (∏ₖ mₖ)² xᵀ A x = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`. -/
private lemma exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum_of_isSymm {A : Matrix C C ℤ}
    (hA : A.IsSymm) {m : C → ℤ} (hAm : A *ᵥ m = 0) (x : C → K) :
    ∃ y : C → K, (∏ k, m k) • x = (fun i ↦ (m i : K) * y i) ∧
      2 * ((∏ k, m k) ^ 2 • (x ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ x)) =
        -∑ i, ∑ j, (A i j : K) * m i * m j * (y i - y j) ^ 2 := by
  classical
  have hy : (∏ k, m k) • x = fun i ↦ (m i : K) * ((∏ k ∈ univ.erase i, m k : ℤ) * x i) := by
    rw [Fintype.prod_smul_eq_smul_prod_erase_smul m x]
    simp only [zsmul_eq_mul]
  have hscale : ((∏ k, m k) • x) ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ ((∏ k, m k) • x) =
      (∏ k, m k) ^ 2 • (x ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ x) := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, sq]
  refine ⟨_, hy, ?_⟩
  rw [← hscale, hy, two_mul_dotProduct_map_intCast_mulVec_eq_neg_sum hA hAm]

/-- The quadratic form of a symmetric integer matrix with nonnegative off-diagonal entries is
negative semidefinite over every ring with a linear order making it an ordered ring
(`IsOrderedRing`), commutative or not, as soon as the matrix kills a vector with positive entries
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_map_intCast_mulVec_nonpos_of_mulVec_eq_zero [LinearOrder K] [IsOrderedRing K]
    {A : Matrix C C ℤ} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j) {m : C → ℤ} (hm : ∀ i, 0 < m i)
    (hA : A.IsSymm) (hAm : A *ᵥ m = 0) (x : C → K) :
    x ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ x ≤ 0 := by
  obtain ⟨y, -, h⟩ := exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum_of_isSymm hA hAm x
  have hsum : 0 ≤ ∑ i, ∑ j, (A i j : K) * m i * m j * (y i - y j) ^ 2 :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_sq_sub_nonneg (A := A.map Int.cast)
      (fun i j hij ↦ Int.cast_nonneg (hnonneg i j hij)) (m := fun i ↦ (m i : K))
      (fun i ↦ Int.cast_nonneg (hm i).le) y i j
  -- The integer `2 (∏ₖ mₖ)²` is positive, and a positive integer multiple of a positive element of
  -- an ordered ring is positive, so this factor cancels without strictness of the order.
  have hpos : (0 : ℤ) < 2 * (∏ k, m k) ^ 2 :=
    mul_pos two_pos (pow_pos (prod_pos fun k _ ↦ hm k) 2)
  refine (smul_nonpos_iff_nonpos_of_pos_left hpos).mp ?_
  rw [mul_smul, two_smul, ← two_mul, h]
  exact neg_nonpos.mpr hsum

/-- Let `A` be a symmetric integer matrix with nonnegative off-diagonal entries and connected
positive-entry graph, killing a vector `m` with positive entries. Then over every ring with a
linear order making it a strict ordered ring (`IsStrictOrderedRing`), commutative or not, its
quadratic form vanishes exactly at the vectors `x` proportional to `m`, that is, with
`mⱼ xᵢ = mᵢ xⱼ` for all `i` and `j`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix C C ℤ} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → ℤ} (hm : ∀ i, 0 < m i) (hA : A.IsSymm) (hAm : A *ᵥ m = 0) (x : C → K) :
    x ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ x = 0 ↔ ∀ i j, (m j : K) * x i = m i * x j := by
  classical
  constructor
  · intro hx
    obtain ⟨y, hPx, h⟩ := exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum_of_isSymm hA hAm x
    rw [hx, smul_zero, mul_zero, zero_eq_neg] at h
    -- Every summand vanishes, so the entries of `y` agree along each edge of the graph.
    have hnonneg' := mul_sq_sub_nonneg (A := A.map Int.cast)
      (fun i j hij ↦ Int.cast_nonneg (hnonneg i j hij)) (m := fun i ↦ (m i : K))
      (fun i ↦ Int.cast_nonneg (hm i).le) y
    have hzero (i j : C) : (A i j : K) * m i * m j * (y i - y j) ^ 2 = 0 :=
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
    have hi := congrFun hPx i
    have hj := congrFun hPx j
    simp only [Pi.smul_apply, zsmul_eq_mul] at hi hj
    refine mul_left_cancel₀ (Int.cast_ne_zero.mpr (prod_pos fun k (_ : k ∈ univ) ↦ hm k).ne') ?_
    calc ((∏ k, m k : ℤ) : K) * ((m j : K) * x i) = m j * (m i * y i) := by
          rw [(Int.cast_commute _ _).left_comm, hi]
      _ = m i * (m j * y j) := by
          rw [hyij, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, mul_comm]
      _ = ((∏ k, m k : ℤ) : K) * ((m i : K) * x j) := by
          rw [(Int.cast_commute (∏ k, m k) (m i : K)).left_comm, hj]
  · intro h
    rcases isEmpty_or_nonempty C with hC | ⟨⟨i₀⟩⟩
    · simp [dotProduct]
    have hx : m i₀ • x = fun j ↦ (m j : K) * x i₀ := funext fun j ↦ by
      simpa [zsmul_eq_mul] using h j i₀
    have h₀ : (m i₀ • x) ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ (m i₀ • x) = 0 := by
      rw [hx, map_intCast_mulVec_mul_const, hAm]
      simp [dotProduct]
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, zsmul_eq_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left
      (Int.cast_ne_zero.mpr (mul_ne_zero (hm i₀).ne' (hm i₀).ne'))

end IntCast

end Matrix
