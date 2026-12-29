/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Monotone.Monovary

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Mul
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Inequalities under doubly stochastic averaging

If `M` is a doubly stochastic matrix and `y = M x`, then every coordinate of `y` is a convex
combination of the coordinates of `x`, with weights the corresponding row of `M`. Jensen's
inequality bounds `φ (y i)` by the same convex combination of the values `φ (x j)`, and summing
over `i`, the column sums of `M` being `1`, gives `∑ i, φ (y i) ≤ ∑ j, φ (x j)` for every convex
`φ`. This is the easy direction of the Hardy–Littlewood–Pólya characterization of majorization;
it is the step through which the forward Schur–Horn inequality passes from the spectrum of a
symmetric operator to its diagonal in an arbitrary orthonormal basis.

Doubly stochastic averaging also cannot increase a sorted pairing. If `x` and `y` monovary (for
instance, both are sorted decreasingly), the rearrangement inequality says that the pairing
`∑ i, x i * y (σ i)` is largest at `σ = 1`. By Birkhoff's theorem every doubly stochastic matrix is
a convex combination of permutation matrices, so `x ⬝ᵥ (M *ᵥ y) ≤ x ⬝ᵥ y`. This is the
combinatorial core of the von Neumann trace inequality.

More generally, a linear function `M ↦ ∑ i, ∑ j, M i j * c i j` takes its smallest and its largest
value on the doubly stochastic matrices at permutation matrices, where it is the assignment cost
`∑ i, c i (σ i)`. This is the step of the Hoffman–Wielandt inequality for normal operators.

## Main results

* `Matrix.sum_smul_permMatrix_mem_doublyStochastic`: a convex combination of permutation matrices
  is doubly stochastic.
* `Matrix.kronecker_mem_doublyStochastic`: a Kronecker product of doubly stochastic matrices is
  doubly stochastic.
* `ConvexOn.sum_map_mulVec_le_of_mem_doublyStochastic`: for a doubly stochastic `M` and a convex
  `φ`, `∑ i, φ ((M *ᵥ x) i) ≤ ∑ i, φ (x i)`.
* `Matrix.mulVec_dotProduct_mulVec_le_of_mem_doublyStochastic`,
  `Matrix.abs_dotProduct_mulVec_le_of_mem_doublyStochastic`: for a doubly stochastic `M`,
  `(M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ x` and `|x ⬝ᵥ (M *ᵥ x)| ≤ x ⬝ᵥ x`.
* `Monovary.dotProduct_mulVec_le_of_mem_doublyStochastic`: for a doubly stochastic `M` and
  monovarying `x` and `y`, `x ⬝ᵥ (M *ᵥ y) ≤ x ⬝ᵥ y`.
* `Matrix.exists_perm_sum_le_sum_mul_of_mem_doublyStochastic`,
  `Matrix.exists_perm_sum_mul_le_sum_of_mem_doublyStochastic`: a linear function of a doubly
  stochastic matrix is bounded below and above by its values at permutation matrices.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), Proposition 4.B.1.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), Chapter II.
-/

public section

open Finset Matrix

namespace Matrix

/-- A convex combination of permutation matrices is doubly stochastic. -/
theorem sum_smul_permMatrix_mem_doublyStochastic {R n : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {s : Finset (Equiv.Perm n)}
    {w : Equiv.Perm n → R} (hw₀ : ∀ σ ∈ s, 0 ≤ w σ) (hw₁ : ∑ σ ∈ s, w σ = 1) :
    ∑ σ ∈ s, w σ • σ.permMatrix R ∈ doublyStochastic R n := by
  -- Check the marginal sums directly: `Convex.sum_mem` requires a field.
  apply mem_doublyStochastic_iff_sum.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun i j ↦ Finset.sum_nonneg fun σ hσ ↦ mul_nonneg (hw₀ σ hσ) (σ.permMatrix_nonneg i j),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic
      (permMatrix_mem_doublyStochastic (R := R)), mul_one, hw₁]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic
      (permMatrix_mem_doublyStochastic (R := R)), mul_one, hw₁]

open scoped Kronecker in
/-- The Kronecker product of two doubly stochastic matrices is doubly stochastic. -/
theorem kronecker_mem_doublyStochastic {R m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Semiring R] [PartialOrder R] [IsOrderedRing R] {A : Matrix m m R}
    {B : Matrix n n R} (hA : A ∈ doublyStochastic R m) (hB : B ∈ doublyStochastic R n) :
    A ⊗ₖ B ∈ doublyStochastic R (m × n) := by
  refine mem_doublyStochastic_iff_sum.2 ⟨fun _ _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hA)
    (nonneg_of_mem_doublyStochastic hB), fun ⟨_, _⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · simp only [Fintype.sum_prod_type, kroneckerMap_apply, ← Finset.mul_sum,
      sum_row_of_mem_doublyStochastic hB, mul_one, sum_row_of_mem_doublyStochastic hA]
  · simp only [Fintype.sum_prod_type, kroneckerMap_apply, ← Finset.mul_sum,
      sum_col_of_mem_doublyStochastic hB, mul_one, sum_col_of_mem_doublyStochastic hA]

end Matrix

variable {𝕜 β n : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup β]
  [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [IsStrictOrderedModule 𝕜 β]
  [Fintype n] [DecidableEq n]

/-- **Convex functions decrease under doubly stochastic averaging.** If `M` is doubly stochastic,
`φ` is convex on `s`, and every coordinate of `x` lies in `s`, then
`∑ i, φ ((M *ᵥ x) i) ≤ ∑ i, φ (x i)`. -/
theorem ConvexOn.sum_map_mulVec_le_of_mem_doublyStochastic {s : Set 𝕜} {φ : 𝕜 → β}
    (hφ : ConvexOn 𝕜 s φ) {M : Matrix n n 𝕜} (hM : M ∈ doublyStochastic 𝕜 n) {x : n → 𝕜}
    (hx : ∀ i, x i ∈ s) : ∑ i, φ ((M *ᵥ x) i) ≤ ∑ i, φ (x i) :=
  calc ∑ i, φ ((M *ᵥ x) i)
      ≤ ∑ i, ∑ j, M i j • φ (x j) := by
        gcongr with i
        simpa [mulVec, dotProduct] using
          hφ.map_sum_le (fun j _ ↦ nonneg_of_mem_doublyStochastic hM)
            (sum_row_of_mem_doublyStochastic hM i) (fun j _ ↦ hx j)
    _ = ∑ j, (∑ i, M i j) • φ (x j) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = ∑ j, φ (x j) := by simp [sum_col_of_mem_doublyStochastic hM]

/-- **Doubly stochastic matrices do not increase the sum of squares.** If `M` is doubly
stochastic, then `(M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ x`: the case `φ = (· ^ 2)` of Jensen's inequality
under doubly stochastic averaging. -/
theorem Matrix.mulVec_dotProduct_mulVec_le_of_mem_doublyStochastic {M : Matrix n n 𝕜}
    (hM : M ∈ doublyStochastic 𝕜 n) (x : n → 𝕜) : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ x := by
  simpa only [dotProduct, sq] using
    (Even.convexOn_pow (𝕜 := 𝕜) even_two).sum_map_mulVec_le_of_mem_doublyStochastic hM
      (fun _ ↦ Set.mem_univ _)

/-- **The quadratic form of a doubly stochastic matrix is bounded by the sum of squares.** If
`M` is doubly stochastic, then `|x ⬝ᵥ (M *ᵥ x)| ≤ x ⬝ᵥ x`, by the Cauchy–Schwarz inequality and
`Matrix.mulVec_dotProduct_mulVec_le_of_mem_doublyStochastic`. -/
theorem Matrix.abs_dotProduct_mulVec_le_of_mem_doublyStochastic {M : Matrix n n 𝕜}
    (hM : M ∈ doublyStochastic 𝕜 n) (x : n → 𝕜) : |x ⬝ᵥ (M *ᵥ x)| ≤ x ⬝ᵥ x := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  refine abs_le_of_sq_le_sq ?_ hx
  calc (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ x (M *ᵥ x)
    _ ≤ (x ⬝ᵥ x) ^ 2 := by
        rw [sq]
        gcongr
        exact mulVec_dotProduct_mulVec_le_of_mem_doublyStochastic hM x

/-- **Doubly stochastic averaging decreases a sorted pairing.** If `x` and `y` monovary and `M` is
doubly stochastic, then `x ⬝ᵥ (M *ᵥ y) ≤ x ⬝ᵥ y`. -/
theorem Monovary.dotProduct_mulVec_le_of_mem_doublyStochastic {x y : n → 𝕜} (hxy : Monovary x y)
    {M : Matrix n n 𝕜} (hM : M ∈ doublyStochastic 𝕜 n) : x ⬝ᵥ (M *ᵥ y) ≤ x ⬝ᵥ y := by
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
  refine convexHull_min ?_
    (convex_halfSpace_le (f := fun A : Matrix n n 𝕜 ↦ x ⬝ᵥ (A *ᵥ y)) ?_ (x ⬝ᵥ y)) hM
  · rintro _ ⟨σ, rfl⟩
    simpa [permMatrix_mulVec, dotProduct] using hxy.sum_mul_comp_perm_le_sum_mul (σ := σ)
  · exact ⟨fun A B ↦ by simp [add_mulVec], fun c A ↦ by simp [smul_mulVec]⟩

/-- **A linear function on the Birkhoff polytope is bounded below at a permutation.** For a doubly
stochastic `M` and every cost `c`, some permutation `σ` has
`∑ i, c i (σ i) ≤ ∑ i, ∑ j, M i j * c i j`. -/
theorem Matrix.exists_perm_sum_le_sum_mul_of_mem_doublyStochastic {M : Matrix n n 𝕜}
    (hM : M ∈ doublyStochastic 𝕜 n) (c : n → n → 𝕜) :
    ∃ σ : Equiv.Perm n, ∑ i, c i (σ i) ≤ ∑ i, ∑ j, M i j * c i j := by
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
  by_contra! h
  -- Otherwise every permutation matrix, hence `M`, lies in the open half-space above `M`.
  have hlin : IsLinearMap 𝕜 fun A : Matrix n n 𝕜 ↦ ∑ i, ∑ j, A i j * c i j :=
    ⟨fun A B ↦ by simp [add_mul, Finset.sum_add_distrib],
      fun r A ↦ by simp [mul_assoc, Finset.mul_sum]⟩
  refine lt_irrefl _ (convexHull_min ?_ (convex_halfSpace_gt hlin _) hM)
  rintro _ ⟨σ, rfl⟩
  simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm] using h σ

/-- **A linear function on the Birkhoff polytope is bounded above at a permutation.** For a doubly
stochastic `M` and every cost `c`, some permutation `σ` has
`∑ i, ∑ j, M i j * c i j ≤ ∑ i, c i (σ i)`. -/
theorem Matrix.exists_perm_sum_mul_le_sum_of_mem_doublyStochastic {M : Matrix n n 𝕜}
    (hM : M ∈ doublyStochastic 𝕜 n) (c : n → n → 𝕜) :
    ∃ σ : Equiv.Perm n, ∑ i, ∑ j, M i j * c i j ≤ ∑ i, c i (σ i) := by
  obtain ⟨σ, hσ⟩ := exists_perm_sum_le_sum_mul_of_mem_doublyStochastic hM (-c)
  exact ⟨σ, by simpa using hσ⟩
