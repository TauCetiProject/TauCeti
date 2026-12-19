/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.CrossProduct.Basic

/-!
# Upper-triangular cross-product automorphisms

In the ordered seven-dimensional weight basis, a nonzero coefficient of the type-`G₂`
cross product has indices satisfying `i + 3 = k + j`, where `k` and `j` are the inputs
and `i` is the output. Upper-triangular matrices preserve the associated filtration.
Their diagonal parts therefore preserve the cross product whenever the matrices do.

This gives the diagonal equations needed to separate an upper-triangular carrier point
into its weight-torus and upper-unitriangular factors. This statement about diagonal parts does
not require invertibility, a field, or a characteristic restriction.

The converse criterion does need a hypothesis on `2`. When `2` is regular in `R`, a matrix
preserving the cross product is upper triangular as soon as its first column is a regular
multiple of `e₀` and its second column lies in the span of `e₀` and `e₁`: the weight basis vectors
`e₀`, `e₁`, `e₂` then span the kernel of the cross product with `e₀`, and the products `e₀ × e₃`,
`e₀ × e₄`, `e₀ × e₅` are multiples of `e₀`, `e₁`, `e₂`. In other words, when `2` is regular, a
matrix preserving the cross product that stabilizes the flag formed by the line of `e₀` and the
plane of `e₀` and `e₁`, and whose entry at `(0, 0)` is regular, is upper triangular.

The cross-product table and normalization are those of
`TauCeti.Algebra.Lie.G2.ShortRoot.CrossProduct.Basic`.

## Main results

* `TauCeti.G2ShortRoot.preservesG2Cross_diagonal_of_isUpperTriangular`: the diagonal part of an
  upper-triangular matrix preserving the cross product preserves it.
* `Matrix.PreservesG2Cross.isUpperTriangular_of_apply_zero_eq_zero`: when `2` is regular, a
  matrix preserving the cross product whose first column is a regular multiple of `e₀` and whose
  second column lies in the span of `e₀` and `e₁` is upper triangular.
-/

public section

open Matrix

namespace TauCeti.G2ShortRoot

variable {R : Type*} [CommRing R]

private theorem crossOperator_eq_zero_of_degree_ne (k i j : Fin 7)
    (h : (i : ℕ) + 3 ≠ (k : ℕ) + j) : crossOperator k i j = 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num at h <;> norm_num [crossOperator_def]

private theorem diagonal_cross_entry_of_isUpperTriangular
    {g : Matrix (Fin 7) (Fin 7) R} (htri : g.IsUpperTriangular)
    (hcross : PreservesG2Cross g) (k i j : Fin 7)
    (hdeg : (i : ℕ) + 3 = (k : ℕ) + j) :
    g i i * (crossOperator k i j : R) =
      g k k * (crossOperator k i j : R) * g j j := by
  have h := congrFun (congrFun ((preservesG2Cross_def g).mp hcross k) i) j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  have hleft : ∑ b : Fin 7, g i b * (crossOperator k b j : R) =
      g i i * (crossOperator k i j : R) := by
    apply Finset.sum_eq_single i
    · intro b _ hbi
      rw [crossOperator_eq_zero_of_degree_ne k b j (by
        intro hb
        apply hbi
        apply Fin.ext
        omega), Int.cast_zero, mul_zero]
    · simp
  have hright : ∑ b : Fin 7, (∑ a : Fin 7,
      g a k * (crossOperator a i b : R)) * g b j =
      g k k * (crossOperator k i j : R) * g j j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · apply Finset.sum_eq_single j
      · intro b _ hbj
        rw [crossOperator_eq_zero_of_degree_ne k i b (by
          intro hb
          apply hbj
          apply Fin.ext
          omega), Int.cast_zero, mul_zero, zero_mul]
      · simp
    · intro a _ hak
      apply Finset.sum_eq_zero
      intro b _
      by_cases hka : k < a
      · rw [htri hka, zero_mul, zero_mul]
      by_cases hjb : j < b
      · rw [htri hjb, mul_zero]
      · rw [crossOperator_eq_zero_of_degree_ne a i b (by
          intro hab
          apply hak
          apply Fin.ext
          simp only [Fin.lt_def] at hka hjb
          omega), Int.cast_zero, mul_zero, zero_mul]
    · simp
  rw [hleft, hright] at h
  exact h

/-- The diagonal part of an upper-triangular matrix preserving the type-`G₂` cross product
also preserves that cross product, over any commutative ring. -/
theorem preservesG2Cross_diagonal_of_isUpperTriangular
    {g : Matrix (Fin 7) (Fin 7) R} (htri : g.IsUpperTriangular)
    (hcross : PreservesG2Cross g) : PreservesG2Cross (diagonal fun i ↦ g i i) := by
  rw [preservesG2Cross_def]
  intro k
  ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hdeg : (i : ℕ) + 3 = (k : ℕ) + j
  · exact diagonal_cross_entry_of_isUpperTriangular htri hcross k i j hdeg
  · rw [crossOperator_eq_zero_of_degree_ne k i j hdeg, Int.cast_zero]
    simp

/-! ### A criterion for upper triangularity -/

/-- The entries of `g (e₀ × eⱼ) = g₀₀ (e₀ × g eⱼ)`, for a matrix `g` preserving the cross product
whose first column is `g₀₀ e₀`. -/
private theorem cross_zero_entry {g : Matrix (Fin 7) (Fin 7) R} (h : PreservesG2Cross g)
    (h0 : ∀ i, i ≠ 0 → g i 0 = 0) (i j : Fin 7) :
    ∑ l, g i l * (crossOperator 0 l j : R) = g 0 0 * ∑ l, (crossOperator 0 i l : R) * g l j := by
  have h' := congrFun (congrFun ((preservesG2Cross_def g).mp h 0) i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_seven, h0, mul_assoc, mul_add] using h'

/-- When `2` is regular, a matrix preserving the cross product whose first column is a regular
multiple of `e₀` maps `e₁` and `e₂` into the kernel of the cross product with `e₀`, the span of
`e₀`, `e₁` and `e₂`. -/
private theorem apply_one_apply_two_eq_zero {g : Matrix (Fin 7) (Fin 7) R}
    (h : PreservesG2Cross g) (h2 : IsRegular (2 : R)) (h00 : IsRegular (g 0 0))
    (h0 : ∀ i, i ≠ 0 → g i 0 = 0) :
    (g 3 1 = 0 ∧ g 4 1 = 0 ∧ g 5 1 = 0 ∧ g 6 1 = 0) ∧
      g 3 2 = 0 ∧ g 4 2 = 0 ∧ g 5 2 = 0 ∧ g 6 2 = 0 := by
  have e01 := cross_zero_entry h h0 0 1
  have e11 := cross_zero_entry h h0 1 1
  have e21 := cross_zero_entry h h0 2 1
  have e31 := cross_zero_entry h h0 3 1
  have e02 := cross_zero_entry h h0 0 2
  have e12 := cross_zero_entry h h0 1 2
  have e22 := cross_zero_entry h h0 2 2
  have e32 := cross_zero_entry h h0 3 2
  simp [Fin.sum_univ_seven, crossOperator_def] at e01 e11 e21 e31 e02 e12 e22 e32
  refine ⟨⟨h00.left (h2.left ?_), h00.left (h2.left ?_), h00.left (h2.left ?_), h00.left ?_⟩,
    h00.left (h2.left ?_), h00.left (h2.left ?_), h00.left (h2.left ?_), h00.left ?_⟩
  · linear_combination e01
  · linear_combination e11
  · linear_combination e21
  · linear_combination e31
  · linear_combination e02
  · linear_combination e12
  · linear_combination e22
  · linear_combination e32

/-- When `2` is regular, a matrix preserving the cross product whose first column is a regular
multiple of `e₀` and whose second column lies in the span of `e₀` and `e₁` has upper-triangular
columns `3`, `4` and `5`: the products `e₀ × e₃`, `e₀ × e₄` and `e₀ × e₅` are multiples of `e₀`,
`e₁` and `e₂`. -/
private theorem apply_three_apply_four_apply_five_eq_zero {g : Matrix (Fin 7) (Fin 7) R}
    (h : PreservesG2Cross g) (h2 : IsRegular (2 : R)) (h00 : IsRegular (g 0 0))
    (h0 : ∀ i, i ≠ 0 → g i 0 = 0) (h21 : g 2 1 = 0) :
    g 4 3 = 0 ∧ g 5 3 = 0 ∧ g 6 3 = 0 ∧ g 5 4 = 0 ∧ g 6 4 = 0 ∧ g 6 5 = 0 := by
  obtain ⟨⟨h31, -, -, -⟩, h32, -, -, -⟩ := apply_one_apply_two_eq_zero h h2 h00 h0
  have e13 := cross_zero_entry h h0 1 3
  have e23 := cross_zero_entry h h0 2 3
  have e33 := cross_zero_entry h h0 3 3
  have e24 := cross_zero_entry h h0 2 4
  have e34 := cross_zero_entry h h0 3 4
  have e35 := cross_zero_entry h h0 3 5
  simp [Fin.sum_univ_seven, crossOperator_def, h0, h21, h31, h32] at e13 e23 e33 e24 e34 e35
  refine ⟨h00.left (h2.left ?_), h00.left (h2.left ?_), h00.left ?_, h00.left (h2.left ?_),
    h00.left ?_, h00.left ?_⟩
  · linear_combination e13
  · linear_combination e23
  · linear_combination e33
  · linear_combination e24
  · linear_combination e34
  · linear_combination e35

/-- **A matrix preserving the cross product is upper triangular as soon as its first two columns
are, when `2` is regular.** Over a commutative ring in which `2` is regular, if the first column
of a matrix preserving the type-`G₂` cross product is a regular multiple of the weight basis
vector `e₀` and its second column lies in the span of `e₀` and `e₁`, then the matrix is upper
triangular. -/
theorem _root_.Matrix.PreservesG2Cross.isUpperTriangular_of_apply_zero_eq_zero
    {g : Matrix (Fin 7) (Fin 7) R} (h : PreservesG2Cross g) (h2 : IsRegular (2 : R))
    (h00 : IsRegular (g 0 0)) (h0 : ∀ i, i ≠ 0 → g i 0 = 0) (h21 : g 2 1 = 0) :
    g.IsUpperTriangular := by
  have h10 : g 1 0 = 0 := h0 1 (by decide)
  have h20 : g 2 0 = 0 := h0 2 (by decide)
  have h30 : g 3 0 = 0 := h0 3 (by decide)
  have h40 : g 4 0 = 0 := h0 4 (by decide)
  have h50 : g 5 0 = 0 := h0 5 (by decide)
  have h60 : g 6 0 = 0 := h0 6 (by decide)
  obtain ⟨⟨h31, h41, h51, h61⟩, h32, h42, h52, h62⟩ := apply_one_apply_two_eq_zero h h2 h00 h0
  obtain ⟨h43, h53, h63, h54, h64, h65⟩ :=
    apply_three_apply_four_apply_five_eq_zero h h2 h00 h0 h21
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

end TauCeti.G2ShortRoot
