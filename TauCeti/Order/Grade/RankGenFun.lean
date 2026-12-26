/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Grade
public import TauCeti.Order.Grade.Sum
public import TauCeti.Order.UpperLower.Grade
import Mathlib.Algebra.Polynomial.Coeff
import TauCeti.Order.Grade.Height

/-!
# Rank-generating functions of finite graded orders

The rank-generating function of a finite order `P` graded by `ℕ` is the polynomial
`∑ a : P, X ^ grade ℕ a`. Its coefficient of `X ^ k` is the number of elements of grade `k`, as an
element of the semiring of coefficients, so over `ℕ` it records the sizes of all the ranks of `P`
at once; and it turns products of graded orders into products of polynomials. This file defines it
over any semiring, describes its coefficients and its values, proves the formulas for products,
disjoint sums and ordinal sums, and computes it for finite chains and for the lattice of subsets of
a finite type. For the lattice of lower sets of a finite poset it is the sum of `X ^ |I|` over the
lower sets `I`.

The grading is any `GradeOrder ℕ P`, so minimal elements need not have grade `0`: shifting all
grades by `1` multiplies the polynomial by `X`. When they do have grade `0`, as for a
`GradeMinOrder ℕ P`, the coefficients are the Whitney numbers of the second kind of `P`.

## Main definitions

* `TauCeti.rankGenFun R P`: the rank-generating function of `P`, with coefficients in `R`.

## Main results

* `TauCeti.coeff_rankGenFun`: the coefficients count the elements of each grade.
* `TauCeti.rankGenFun_eq_of_grade_apply_eq`: a bijection that preserves the grade preserves the
  rank-generating function.
* `TauCeti.rankGenFun_congr`: isomorphic orders, graded by `ℕ` with minimal elements in grade `0`,
  have the same rank-generating function.
* `TauCeti.rankGenFun_prod`, `TauCeti.rankGenFun_pi`: the rank-generating function of a product,
  graded by the sum of the grades of the coordinates, is the product of the rank-generating
  functions.
* `TauCeti.rankGenFun_sum`, `TauCeti.rankGenFun_sumLex`: the rank-generating functions of a
  disjoint sum and of an ordinal sum.
* `TauCeti.rankGenFun_sumLex_of_isMax`: the formula for an ordinal sum `P ⊕ₗ Q` holds for every
  grading of `P ⊕ₗ Q` with minimal elements in grade zero, if `P` and `Q` are graded in this way too
  and `P` is nonempty.
* `TauCeti.rankGenFun_fin`: for `Fin n` it is `1 + X + ⋯ + X ^ (n - 1)`.
* `TauCeti.rankGenFun_finset`: for the finite subsets of a type with `n` elements it is
  `(1 + X) ^ n`.
* `TauCeti.rankGenFun_lowerSet`: for the lower sets `I` of a finite poset it is `∑ I, X ^ |I|`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.1 (the definition, and the values for chains and boolean algebras) and §3.2,
  pp. 283–284 (products, with formula (3.3), disjoint sums and ordinal sums).
* The Lean development <https://github.com/AxiomMath/EnumerativeCombinatorics> by Colin Defant, at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). `TauCeti.rankGenFun`,
  `TauCeti.rankGenFun_prod`, `TauCeti.rankGenFun_fin` and `TauCeti.rankGenFun_finset` are adapted
  from its `EnumerativeCombinatorics.rankGenFun`, `EnumerativeCombinatorics.rankGenFun_prod`,
  `EnumerativeCombinatorics.rankGenFun_fin` and `EnumerativeCombinatorics.rankGenFun_finset`, in
  `EnumerativeCombinatorics/Definitions.lean`, `EnumerativeCombinatorics/Poset/Graded.lean` and
  `EnumerativeCombinatorics/Poset/RankExamples.lean`.
-/

public section

open Finset Polynomial

namespace TauCeti

section Semiring

variable (R : Type*) [Semiring R]

/-- The rank-generating function `∑ a : P, X ^ grade ℕ a` of a finite order `P` graded by `ℕ`. -/
noncomputable def rankGenFun (P : Type*) [Preorder P] [Fintype P] [GradeOrder ℕ P] : R[X] :=
  ∑ a : P, X ^ grade ℕ a

variable (P Q : Type*) [Preorder P] [Fintype P] [GradeOrder ℕ P]
  [Preorder Q] [Fintype Q] [GradeOrder ℕ Q]

/-- The rank-generating function is the sum of `X ^ grade ℕ a` over the elements `a`. -/
theorem rankGenFun_def : rankGenFun R P = ∑ a : P, X ^ grade ℕ a := (rfl)

/-- The coefficient of `X ^ k` in the rank-generating function is the number of elements of
grade `k`. -/
@[simp]
theorem coeff_rankGenFun (k : ℕ) : (rankGenFun R P).coeff k = #{a : P | grade ℕ a = k} := by
  simp [rankGenFun_def, coeff_X_pow, eq_comm]

/-- If all grades are smaller than `n`, the rank-generating function is the sum over `k < n` of
the number of elements of grade `k` times `X ^ k`. -/
theorem rankGenFun_eq_sum_range {n : ℕ} (hn : ∀ a : P, grade ℕ a < n) :
    rankGenFun R P = ∑ k ∈ range n, C (#{a : P | grade ℕ a = k} : R) * X ^ k := by
  rw [rankGenFun_def,
    ← sum_fiberwise_of_maps_to' (fun a _ ↦ mem_range.2 (hn a)) fun k ↦ (X : R[X]) ^ k]
  simp only [sum_const, nsmul_eq_mul, C_eq_natCast]

/-- Changing the coefficients along a ring homomorphism takes rank-generating functions to
rank-generating functions. -/
@[simp]
theorem map_rankGenFun {S : Type*} [Semiring S] (f : R →+* S) :
    (rankGenFun R P).map f = rankGenFun S P := by
  simp [rankGenFun_def, Polynomial.map_sum]

/-- The value of the rank-generating function at `x` is `∑ a : P, x ^ grade ℕ a`. -/
theorem eval_rankGenFun (x : R) : (rankGenFun R P).eval x = ∑ a : P, x ^ grade ℕ a := by
  simp only [rankGenFun_def, eval_finsetSum, eval_X_pow]

/-- The value of the rank-generating function at `1` is the number of elements. -/
@[simp]
theorem eval_one_rankGenFun : (rankGenFun R P).eval 1 = Fintype.card P := by
  simp [eval_rankGenFun]

/-- The rank-generating function of an empty order is zero. -/
@[simp]
theorem rankGenFun_of_isEmpty [IsEmpty P] : rankGenFun R P = 0 := by
  simp [rankGenFun_def]

variable {P Q} in
/-- A bijection that preserves the grade preserves the rank-generating function. -/
theorem rankGenFun_eq_of_grade_apply_eq (e : P ≃ Q) (he : ∀ a, grade ℕ (e a) = grade ℕ a) :
    rankGenFun R P = rankGenFun R Q := by
  simp only [rankGenFun_def]
  exact Fintype.sum_equiv e _ _ fun a ↦ by rw [he]

/-- The rank-generating function of the chain `Fin n` is `1 + X + ⋯ + X ^ (n - 1)`. -/
@[simp]
theorem rankGenFun_fin (n : ℕ) : rankGenFun R (Fin n) = ∑ i ∈ range n, X ^ i := by
  simp only [rankGenFun_def, Fin.grade_eq_val]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (X : R[X]) ^ i) n

/-- The rank-generating function of the finite subsets of a type with `n` elements, graded by
cardinality, is `(1 + X) ^ n`. -/
@[simp]
theorem rankGenFun_finset (α : Type*) [Fintype α] :
    rankGenFun R (Finset α) = (1 + X) ^ Fintype.card α := by
  -- The binomial theorem over subsets needs commuting coefficients, so work over `ℕ` first.
  have h : rankGenFun ℕ (Finset α) = (1 + X) ^ Fintype.card α := by
    simpa [rankGenFun_def, add_comm] using Fintype.sum_pow_mul_eq_add_pow α (X : ℕ[X]) 1
  rw [← map_rankGenFun ℕ _ (Nat.castRingHom R), h]
  simp

/-- The rank-generating function of the lattice of lower sets of a finite poset, graded by
cardinality, is the sum of `X ^ |I|` over the lower sets `I`. -/
theorem rankGenFun_lowerSet (α : Type*) [PartialOrder α] [Finite α] [Fintype (LowerSet α)] :
    rankGenFun R (LowerSet α) = ∑ I : LowerSet α, X ^ (I : Set α).ncard := by
  simp only [rankGenFun_def, LowerSet.grade_eq]

/-- The rank-generating function of the disjoint sum of two graded orders is the sum of their
rank-generating functions. -/
@[simp]
theorem rankGenFun_sum : rankGenFun R (P ⊕ Q) = rankGenFun R P + rankGenFun R Q := by
  simp [rankGenFun_def]

/-- If all maximal elements of `P` have grade `m` and minimal elements of `Q` have grade `0`, the
rank-generating function of the ordinal sum `P ⊕ₗ Q`, graded by `Sum.Lex.gradeOrder`, is that of `P`
plus `X ^ (m + 1)` times that of `Q`. -/
@[simp]
theorem rankGenFun_sumLex (P Q : Type*) [Preorder P] [Fintype P] [GradeOrder ℕ P] [Preorder Q]
    [Fintype Q] [GradeMinOrder ℕ Q] {m : ℕ} (hm : ∀ a : P, IsMax a → grade ℕ a = m) :
    letI : GradeOrder ℕ (P ⊕ₗ Q) := Sum.Lex.gradeOrder hm
    rankGenFun R (P ⊕ₗ Q) = rankGenFun R P + X ^ (m + 1) * rankGenFun R Q := by
  let _ : GradeOrder ℕ (P ⊕ₗ Q) := Sum.Lex.gradeOrder hm
  simp [rankGenFun_def, ← toLex.sum_comp, pow_add, mul_sum]

/-- Let `P`, `Q` and the ordinal sum `P ⊕ₗ Q` be graded with minimal elements in grade zero, and let
`a` be a maximal element of `P`. Then the rank-generating function of `P ⊕ₗ Q` is that of `P` plus
`X ^ (grade ℕ a + 1)` times that of `Q`. -/
theorem rankGenFun_sumLex_of_isMax {P : Type*} (Q : Type*) [Preorder P] [Preorder Q] [Fintype P]
    [Fintype Q] [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q] [GradeMinOrder ℕ (P ⊕ₗ Q)] {a : P}
    (ha : IsMax a) :
    rankGenFun R (P ⊕ₗ Q) = rankGenFun R P + X ^ (grade ℕ a + 1) * rankGenFun R Q := by
  simp only [rankGenFun_def, ← toLex.sum_comp fun x : P ⊕ₗ Q ↦ (X : R[X]) ^ grade ℕ x,
    Fintype.sum_sum_type, Sum.Lex.grade_inl_eq_grade, Sum.Lex.grade_inr_of_isMax ha, pow_add,
    mul_sum]

end Semiring

/-- Isomorphic finite orders, graded by `ℕ` with minimal elements in grade zero, have the same
rank-generating function. In particular the rank-generating function does not depend on the choice
of such a grading.

This fails for a general `GradeOrder ℕ`, whose grades can be shifted by a constant. -/
theorem rankGenFun_congr (R : Type*) [Semiring R] {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q] (e : P ≃o Q) :
    rankGenFun R P = rankGenFun R Q :=
  rankGenFun_eq_of_grade_apply_eq R e.toEquiv fun a ↦ ENat.natCast_inj.1 <| by
    simp [grade_eq_height]

/-- The rank-generating function of a product of two graded orders is the product of their
rank-generating functions. -/
@[simp]
theorem rankGenFun_prod (R : Type*) [Semiring R] (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] [GradeOrder ℕ P] [GradeOrder ℕ Q] :
    rankGenFun R (P × Q) = rankGenFun R P * rankGenFun R Q := by
  simp only [rankGenFun_def, Prod.grade_eq_add, pow_add, Fintype.sum_mul_sum,
    Fintype.sum_prod_type]

/-- The rank-generating function of a finite product of graded orders is the product of their
rank-generating functions. -/
@[simp]
theorem rankGenFun_pi (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Type*) [∀ i, PartialOrder (P i)] [∀ i, Fintype (P i)] [∀ i, GradeOrder ℕ (P i)] :
    rankGenFun R (∀ i, P i) = ∏ i, rankGenFun R (P i) := by
  simp only [rankGenFun_def, Pi.grade_eq_sum, ← prod_pow_eq_pow_sum, Fintype.prod_sum]

end TauCeti
