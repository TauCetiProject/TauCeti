/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Invariant bilinear forms on `gl n R`

Let `Φ` be an invariant bilinear form on the Lie algebra `gl n R = Matrix n n R` over a commutative
ring `R`. It pairs the matrix unit `Eᵢⱼ`, for `i ≠ j`, only with `Eⱼᵢ`, and the diagonal matrices
only with each other. So `Φ x y` depends only on the diagonal entries of `x` and `y` and on the
pairs of opposite entries `xᵢⱼ`, `yⱼᵢ`. In particular `Φ` vanishes on pairs of a strictly upper
triangular and an upper triangular matrix, and on lower triangular matrices it depends only on the
diagonals.

It follows that `Φ` is symmetric. Nothing is assumed about the characteristic of `R`.

## Main results

* `LinearMap.BilinForm.lieInvariant.apply_single_single_eq_zero`: the vanishing on matrix units.
* `LinearMap.BilinForm.lieInvariant.apply_eq_apply_of_forall_single`: the values of `Φ` are
  determined by the pairs of diagonal entries and the pairs of opposite entries.
* `LinearMap.BilinForm.lieInvariant.isSymm_matrix`: an invariant form on `gl n R` is symmetric.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_strictUpperTriangular`: the strictly upper
  triangular matrices are orthogonal to the upper triangular ones.
* `LinearMap.BilinForm.lieInvariant.apply_eq_apply_diagonal_of_mem_lowerTriangular`: on lower
  triangular matrices, `Φ` depends only on the diagonals.
-/

public section

open Matrix TauCeti

namespace LinearMap.BilinForm.lieInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
  {Φ : LinearMap.BilinForm R (Matrix n n R)}

/-- An invariant form on `gl n R` pairs matrix units only if both are diagonal or if they are
opposite to each other. -/
theorem apply_single_single_eq_zero (hΦ : Φ.lieInvariant (Matrix n n R)) {i j k l : n}
    (h : ¬(i = j ∧ k = l)) (h' : ¬(i = l ∧ j = k)) (r s : R) :
    Φ (Matrix.single i j r) (Matrix.single k l s) = 0 := by
  by_cases hij : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hij
    have hne : i ≠ j := fun hij ↦ h ⟨hij, hij⟩
    have := hΦ (Matrix.single i j r) (Matrix.single j j 1) (Matrix.single i j s)
    simpa [LieRing.of_associative_ring_bracket, hne, hne.symm] using this
  · have key (a : n) : ((if a = i then 1 else 0) - (if a = j then 1 else 0) +
        ((if a = k then 1 else 0) - if a = l then 1 else 0)) *
          Φ (Matrix.single i j r) (Matrix.single k l s) = 0 := by
      have hD (i j : n) (r : R) : ⁅Matrix.single a a (1 : R), Matrix.single i j r⁆ =
          ((if a = i then 1 else 0) - if a = j then 1 else 0 : R) • Matrix.single i j r := by
        rw [lie_single_of_mem_diagonalCartan (single_self_mem_diagonalCartan a 1)]
        simp [Matrix.single_apply]
      have := hΦ (Matrix.single a a 1) (Matrix.single i j r) (Matrix.single k l s)
      rw [hD, hD, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
      rw [add_mul, this, neg_add_cancel]
    have hi := key i
    have hj := key j
    have hk := key k
    have hl := key l
    grind

/-- The values of an invariant form on `gl n R` are determined by the pairs of diagonal entries and
the pairs of opposite entries. -/
theorem apply_eq_apply_of_forall_single (hΦ : Φ.lieInvariant (Matrix n n R))
    {x y x' y' : Matrix n n R}
    (hdiag : ∀ i k : n, Φ (Matrix.single i i (x i i)) (Matrix.single k k (y k k)) =
      Φ (Matrix.single i i (x' i i)) (Matrix.single k k (y' k k)))
    (hopp : ∀ i j : n, i ≠ j → Φ (Matrix.single i j (x i j)) (Matrix.single j i (y j i)) =
      Φ (Matrix.single i j (x' i j)) (Matrix.single j i (y' j i))) :
    Φ x y = Φ x' y' := by
  have key (x y : Matrix n n R) : Φ x y =
      ∑ i, ∑ j, ∑ k, ∑ l, Φ (Matrix.single i j (x i j)) (Matrix.single k l (y k l)) := by
    conv_lhs => rw [matrix_eq_sum_single x]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [matrix_eq_sum_single y]
    simp only [map_sum]
  rw [key, key]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
    fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : i = j ∧ k = l
  · obtain ⟨rfl, rfl⟩ := h
    exact hdiag i k
  by_cases h' : i = l ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h'
    exact hopp i j fun hij ↦ h ⟨hij, hij.symm⟩
  rw [hΦ.apply_single_single_eq_zero h h', hΦ.apply_single_single_eq_zero h h']

/-- **An invariant form on `gl n R` is symmetric**, over every commutative ring `R`. -/
theorem isSymm_matrix (hΦ : Φ.lieInvariant (Matrix n n R)) : Φ.IsSymm := by
  -- the brackets of opposite matrix units with each other and with diagonal ones
  have h1 {i j : n} (hij : i ≠ j) : Φ (Matrix.single i i 1) (Matrix.single i i 1) -
      Φ (Matrix.single j j 1) (Matrix.single i i 1) =
        Φ (Matrix.single j i 1) (Matrix.single i j 1) := by
    simpa [LieRing.of_associative_ring_bracket, hij, hij.symm] using
      hΦ (Matrix.single i j 1) (Matrix.single j i 1) (Matrix.single i i 1)
  have h2 {i j : n} (hij : i ≠ j) : Φ (Matrix.single i i 1) (Matrix.single j j 1) -
      Φ (Matrix.single j j 1) (Matrix.single j j 1) =
        -Φ (Matrix.single j i 1) (Matrix.single i j 1) := by
    simpa [LieRing.of_associative_ring_bracket, hij, hij.symm] using
      hΦ (Matrix.single i j 1) (Matrix.single j i 1) (Matrix.single j j 1)
  have h3 {i j : n} (hij : i ≠ j) : -Φ (Matrix.single i j 1) (Matrix.single j i 1) =
      Φ (Matrix.single i i 1) (Matrix.single j j 1) -
        Φ (Matrix.single i i 1) (Matrix.single i i 1) := by
    simpa [LieRing.of_associative_ring_bracket, hij, hij.symm] using
      hΦ (Matrix.single i j 1) (Matrix.single i i 1) (Matrix.single j i 1)
  have hopp {i j : n} (hij : i ≠ j) : Φ (Matrix.single i j 1) (Matrix.single j i 1) =
      Φ (Matrix.single j i 1) (Matrix.single i j 1) := by
    linear_combination -h1 hij.symm - h2 hij
  refine isSymm_iff_flip.mpr ((Matrix.stdBasis R n n).ext fun ⟨i, j⟩ ↦
    (Matrix.stdBasis R n n).ext fun ⟨k, l⟩ ↦ ?_)
  rw [flip_apply, Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
  by_cases h : i = j ∧ k = l
  · obtain ⟨rfl, rfl⟩ := h
    rcases eq_or_ne i k with rfl | hik
    · rfl
    · linear_combination h3 hik - h1 hik + hopp hik
  by_cases h' : i = l ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h'
    exact hopp fun hij ↦ h ⟨hij.symm, hij⟩
  rw [hΦ.apply_single_single_eq_zero h h', hΦ.apply_single_single_eq_zero
    (fun h1 ↦ h h1.symm) fun h1 ↦ h' ⟨h1.2.symm, h1.1.symm⟩]

variable [LinearOrder n]

/-- For an invariant form on `gl n R`, the strictly upper triangular matrices are orthogonal to the
upper triangular ones. -/
theorem apply_eq_zero_of_mem_strictUpperTriangular (hΦ : Φ.lieInvariant (Matrix n n R))
    {x y : Matrix n n R} (hx : x ∈ strictUpperTriangular R n) (hy : y ∈ upperTriangular R n) :
    Φ x y = 0 := by
  rw [mem_strictUpperTriangular_iff] at hx
  rw [mem_upperTriangular_iff] at hy
  rw [← LinearMap.map_zero (Φ 0)]
  refine hΦ.apply_eq_apply_of_forall_single (fun i k ↦ by simp [hx i i le_rfl]) fun i j _ ↦ ?_
  rcases le_or_gt j i with hij | hij
  · simp [hx i j hij]
  · simp [hy j i hij]

/-- On lower triangular matrices, an invariant form on `gl n R` depends only on the diagonals. -/
theorem apply_eq_apply_diagonal_of_mem_lowerTriangular (hΦ : Φ.lieInvariant (Matrix n n R))
    {x y : Matrix n n R} (hx : x ∈ lowerTriangular R n) (hy : y ∈ lowerTriangular R n) :
    Φ x y = Φ (diagonal x.diag) (diagonal y.diag) := by
  rw [mem_lowerTriangular_iff] at hx hy
  refine hΦ.apply_eq_apply_of_forall_single (fun i k ↦ by simp) fun i j hij ↦ ?_
  rcases hij.lt_or_gt with hij | hij
  · simp [hx i j hij, hij.ne]
  · simp [hy j i hij, hij.ne]

end LinearMap.BilinForm.lieInvariant
