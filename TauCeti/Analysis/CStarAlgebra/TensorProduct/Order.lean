/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.TensorProduct
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Positive matrix pairings in C⋆-tensor products

For matrices `M` over `A` and `P` over `B` and a C⋆-norm `N` on `A ⊗[ℂ] B`, the pairing
`∑ i j, M i j ⊗ P i j` of their entries is an element of the C⋆-tensor product
`CStarTensorProduct N`. It is positive when `M` and `P` are, and it is monotone in each of them.
These are the order inputs for the inner products and operator bounds on external tensor products
of Hilbert C⋆-modules.

## Main declarations

* `TauCeti.CStarTensorProduct.of_sum_tmul_nonneg`: the pairing of positive matrices is positive.
* `TauCeti.CStarTensorProduct.of_sum_tmul_le_smul`: `M' ≤ c M` and `P' ≤ d P` give
  `∑ i j, M' i j ⊗ P' i j ≤ c d ∑ i j, M i j ⊗ P i j` for positive `M'`, `P'`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (N : CStarTensorNorm A B) [PartialOrder (CStarTensorProduct N)]
  [StarOrderedRing (CStarTensorProduct N)] {n : Type*} [Fintype n]

/-- For positive matrices `M` over `A` and `P` over `B` and any C⋆-norm `N` on `A ⊗[ℂ] B`, the
element `∑ i j, M i j ⊗ P i j` of the C⋆-tensor product is positive. -/
theorem of_sum_tmul_nonneg {M : CStarMatrix n n A} {P : CStarMatrix n n B} (hM : 0 ≤ M)
    (hP : 0 ≤ P) : 0 ≤ of N (∑ i, ∑ j, M i j ⊗ₜ[ℂ] P i j) := by
  -- Writing `M = R⋆ R` and `P = Q⋆ Q`, the element is the sum of the squares `z⋆ z` of
  -- `z k l = ∑ i, R k i ⊗ Q l i`.
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  obtain ⟨Q, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  let f (i j k l : n) : A ⊗[ℂ] B := (star (R k i) * R k j) ⊗ₜ (star (Q l i) * Q l j)
  have h₁ : ∑ i, ∑ j, (star R * R) i j ⊗ₜ[ℂ] (star Q * Q) i j =
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, f]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h₂ (k l : n) : star (∑ i, R k i ⊗ₜ[ℂ] Q l i) * ∑ j, R k j ⊗ₜ[ℂ] Q l j =
      ∑ i, ∑ j, f i j k l := by
    simp only [star_sum, TensorProduct.star_tmul, Finset.sum_mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, f]
  rw [h₁, Finset.sum_comm_pairs]
  simp only [← h₂, map_sum, map_mul, map_star]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => star_mul_self_nonneg _

/-- `∑ i j, M i j ⊗ P i j` is monotone in positive matrices: `M' ≤ c M` and `P' ≤ d P` give
`∑ i j, M' i j ⊗ P' i j ≤ c d ∑ i j, M i j ⊗ P i j` in the C⋆-tensor product for any C⋆-norm
`N`. -/
theorem of_sum_tmul_le_smul {M M' : CStarMatrix n n A} {P P' : CStarMatrix n n B} {c d : ℂ}
    (hM' : 0 ≤ M') (hP' : 0 ≤ P') (hM : M' ≤ c • M) (hP : P' ≤ d • P) :
    of N (∑ i, ∑ j, M' i j ⊗ₜ[ℂ] P' i j) ≤ (c * d) • of N (∑ i, ∑ j, M i j ⊗ₜ[ℂ] P i j) := by
  have e (i j : n) : (c * d) • (M i j ⊗ₜ[ℂ] P i j) - M' i j ⊗ₜ[ℂ] P' i j =
      (c • M - M') i j ⊗ₜ[ℂ] (d • P) i j + M' i j ⊗ₜ[ℂ] (d • P - P') i j := by
    simp only [CStarMatrix.sub_apply, CStarMatrix.smul_apply, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]
    rw [← TensorProduct.smul_tmul']
    simp only [TensorProduct.tmul_smul, smul_smul]
    abel
  rw [← sub_nonneg, ← map_smul, ← map_sub]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, e, Finset.sum_add_distrib, map_add]
  exact add_nonneg (of_sum_tmul_nonneg N (sub_nonneg.2 hM) (hP'.trans hP))
    (of_sum_tmul_nonneg N hM' (sub_nonneg.2 hP))

end CStarTensorProduct

end TauCeti
