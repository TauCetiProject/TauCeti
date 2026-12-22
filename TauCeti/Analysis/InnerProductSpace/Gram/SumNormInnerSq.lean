/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DesignCol

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.CastCard
import TauCeti.Analysis.InnerProductSpace.Gram.RowSum
import TauCeti.Analysis.Matrix.Frobenius

/-!
# The squared entries of a Gram matrix

For a finite family `x : ι → E` in an inner product space over `𝕜` (`ℝ` or `ℂ`), the sum
`∑ i, ∑ j, ‖⟪x i, x j⟫‖²` of the squared entries of its Gram matrix is bounded below in terms of
the squared norms of the family, `(∑ i, ‖x i‖²)² ≤ d ∑ i, ∑ j, ‖⟪x i, x j⟫‖²`, and bounded above
by the near-orthogonality of a family of unit vectors. Together they give the Welch bound for a
nonempty family of `n` unit vectors with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` in a space of finite
dimension `d`: `n ≤ d (1 + (n - 1) α²)`.

## Main statements

* `Matrix.sum_sum_norm_inner_designCol_sq`, `Matrix.sq_sum_norm_designCol_sq_le`: the Gram
  matrices `Aᴴ A` and `A Aᴴ` have the same squared entry sum, and
  `(∑ j ‖a_j‖²)² ≤ m ∑ j, ∑ k |⟪a_j, a_k⟫|²` for the columns `a_j ∈ 𝕜ᵐ` of `A`.
* `Matrix.sum_sum_norm_mul_conjTranspose_sub_smul_one_sq`: the squared entry sum of
  `A Aᴴ - c I` in terms of the inner products and the norms of the columns of `A`.
* `TauCeti.sq_sum_norm_sq_le_finrank_mul_sum_sum_norm_inner_sq`:
  `(∑ i, ‖x i‖²)² ≤ d ∑ i, ∑ j, ‖⟪x i, x j⟫‖²`.
* `TauCeti.sum_sum_norm_inner_sq_le_of_norm_inner_le`: for vectors of norm at most `1` with
  `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j`, `∑ i, ∑ j, ‖⟪x i, x j⟫‖² ≤ n (1 + (n - 1) α²)`.
* `TauCeti.card_le_finrank_mul_one_add_mul_sq`: the Welch bound `n ≤ d (1 + (n - 1) α²)`.

## Implementation notes

The matrix inequality compares the traces of `A Aᴴ` and `(A Aᴴ)²` by Cauchy–Schwarz, following
the proof of Foucart–Rauhut, Theorem 5.7. The inequality for a family is the matrix inequality in
the coordinates of an orthonormal basis: the coordinate vectors of the family are the columns of a
`d × n` matrix. The coherence bounds of
`TauCeti.Analysis.Matrix.Coherence` are the special case of the columns of a matrix.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, Theorem 5.7, p. 114.
* L. R. Welch, *Lower bounds on the maximum cross correlation of signals*,
  IEEE Trans. Inform. Theory 20 (1974), 397–399.
-/

public section

open Module

open Finset
open scoped InnerProductSpace Matrix

namespace Matrix

variable {𝕜 m ι : Type*} [RCLike 𝕜] [Fintype m] [Fintype ι]

/-- The squared norms of the inner products of the columns of `A` sum to the squared norms of the
entries of `A Aᴴ`: the Gram matrices `Aᴴ A` and `A Aᴴ` have the same squared entry sum. -/
theorem sum_sum_norm_inner_designCol_sq (A : Matrix m ι 𝕜) :
    ∑ j, ∑ k, ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2 = ∑ p, ∑ q, ‖(A * Aᴴ) p q‖ ^ 2 := by
  -- The inner products of the columns are the entries of `Aᴴ * A`.
  have hgram (j k : ι) : ⟪A.designCol j, A.designCol k⟫_𝕜 = (Aᴴ * A) j k := by
    rw [designCol_def, designCol_def]
    exact inner_matrix_col_col A A j k
  simp only [hgram, ← re_trace_mul_conjTranspose_self, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [trace_mul_comm Aᴴ, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The squared column norms and the inner products of the columns of `A : Matrix m ι 𝕜` satisfy
`(∑ j ‖a_j‖²)² ≤ m ∑ j, ∑ k |⟪a_j, a_k⟫|²`. -/
theorem sq_sum_norm_designCol_sq_le (A : Matrix m ι 𝕜) :
    (∑ j, ‖A.designCol j‖ ^ 2) ^ 2 ≤
      Fintype.card m * ∑ j, ∑ k, ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2 := by
  rw [sum_sum_norm_inner_designCol_sq]
  have hdiag : ∑ j, ‖A.designCol j‖ ^ 2 ≤ ∑ p, ‖(A * Aᴴ) p p‖ := calc
    ∑ j, ‖A.designCol j‖ ^ 2 = RCLike.re (A * Aᴴ).trace := by
      rw [re_trace_mul_conjTranspose_self, sum_comm]
      simp only [EuclideanSpace.norm_sq_eq, designCol_apply]
    _ = ∑ p, RCLike.re ((A * Aᴴ) p p) := by simp only [trace, map_sum, diag_apply]
    _ ≤ ∑ p, ‖(A * Aᴴ) p p‖ := sum_le_sum fun p _ ↦ RCLike.re_le_norm _
  calc (∑ j, ‖A.designCol j‖ ^ 2) ^ 2 ≤ (∑ p, ‖(A * Aᴴ) p p‖) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hdiag 2
    _ ≤ Fintype.card m * ∑ p, ‖(A * Aᴴ) p p‖ ^ 2 := by
        simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s := univ)
          (f := fun p ↦ ‖(A * Aᴴ) p p‖)
    _ ≤ Fintype.card m * ∑ p, ∑ q, ‖(A * Aᴴ) p q‖ ^ 2 := by
        gcongr with p
        exact single_le_sum (f := fun q ↦ ‖(A * Aᴴ) p q‖ ^ 2) (fun _ _ ↦ by positivity)
          (mem_univ p)

/-- For a real `c`, the squared entries of `A Aᴴ - c I` sum to
`∑ j, ∑ k |⟪a_j, a_k⟫|² - 2 c ∑ j ‖a_j‖² + c² m` for the columns `a_j ∈ 𝕜ᵐ` of `A`. -/
theorem sum_sum_norm_mul_conjTranspose_sub_smul_one_sq [DecidableEq m] (A : Matrix m ι 𝕜)
    (c : ℝ) :
    ∑ p, ∑ q, ‖(A * Aᴴ - c • (1 : Matrix m m 𝕜)) p q‖ ^ 2 =
      ∑ j, ∑ k, ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2 -
        2 * c * ∑ j, ‖A.designCol j‖ ^ 2 + c ^ 2 * Fintype.card m := by
  have hdiag (p : m) : ‖(A * Aᴴ) p p - (c : 𝕜)‖ ^ 2 =
      ‖(A * Aᴴ) p p‖ ^ 2 - 2 * c * RCLike.re ((A * Aᴴ) p p) + c ^ 2 := by
    rw [@norm_sub_sq 𝕜]
    simp only [RCLike.inner_apply, RCLike.mul_re, RCLike.conj_re, RCLike.ofReal_re,
      RCLike.conj_im, RCLike.ofReal_im, norm_algebraMap', Real.norm_eq_abs, sq_abs]
    ring
  have hrow (p : m) : ∑ q, ‖(A * Aᴴ - c • (1 : Matrix m m 𝕜)) p q‖ ^ 2 =
      ∑ q, ‖(A * Aᴴ) p q‖ ^ 2 - 2 * c * RCLike.re ((A * Aᴴ) p p) + c ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ p),
      ← add_sum_erase univ (fun q ↦ ‖(A * Aᴴ) p q‖ ^ 2) (mem_univ p), Matrix.sub_apply,
      Matrix.smul_apply, one_apply_eq, RCLike.real_smul_eq_coe_mul, mul_one, hdiag]
    have hoff : ∑ q ∈ univ.erase p, ‖(A * Aᴴ - c • (1 : Matrix m m 𝕜)) p q‖ ^ 2 =
        ∑ q ∈ univ.erase p, ‖(A * Aᴴ) p q‖ ^ 2 :=
      sum_congr rfl fun q hq ↦ by
        rw [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne (ne_of_mem_erase hq).symm,
          smul_zero, sub_zero]
    rw [hoff]
    ring
  have htr : ∑ p, RCLike.re ((A * Aᴴ) p p) = ∑ j, ‖A.designCol j‖ ^ 2 := by
    have h := re_trace_mul_conjTranspose_self A
    simp only [trace, diag_apply, map_sum] at h
    rw [h, sum_comm]
    simp only [EuclideanSpace.norm_sq_eq, designCol_apply]
  simp only [hrow, sum_add_distrib, sum_sub_distrib, ← mul_sum, htr,
    sum_sum_norm_inner_designCol_sq, sum_const, card_univ, nsmul_eq_mul]
  ring

end Matrix

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- For a finite family `x` in an inner product space of finite dimension `d`,
`(∑ i, ‖x i‖²)² ≤ d ∑ i, ∑ j, ‖⟪x i, x j⟫‖²`. -/
theorem sq_sum_norm_sq_le_finrank_mul_sum_sum_norm_inner_sq [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (x : ι → E) :
    (∑ i, ‖x i‖ ^ 2) ^ 2 ≤ finrank 𝕜 E * ∑ i, ∑ j, ‖⟪x i, x j⟫_𝕜‖ ^ 2 := by
  set b := stdOrthonormalBasis 𝕜 E
  -- The coordinate vectors of the family are the columns of `A`.
  set A : Matrix (Fin (finrank 𝕜 E)) ι 𝕜 := Matrix.of fun p i ↦ b.repr (x i) p
  have hA (i : ι) : A.designCol i = b.repr (x i) := by
    ext p
    simp [A, Matrix.designCol_apply]
  simpa only [hA, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map,
    Fintype.card_fin] using A.sq_sum_norm_designCol_sq_le

/-- For `n` vectors of norm at most `1` with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j`, the squared entries
of the Gram matrix sum to at most `n (1 + (n - 1) α²)`. -/
theorem sum_sum_norm_inner_sq_le_of_norm_inner_le [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x : ι → E} (hx : ∀ i, ‖x i‖ ≤ 1) {α : ℝ}
    (hxα : ∀ i j, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ ≤ α) :
    ∑ i, ∑ j, ‖⟪x i, x j⟫_𝕜‖ ^ 2 ≤
      Fintype.card ι * (1 + ((Fintype.card ι : ℝ) - 1) * α ^ 2) := by
  classical
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ ?_).trans_eq
    (by rw [Finset.card_univ, nsmul_eq_mul])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), norm_inner_self_eq_norm_sq]
  refine add_le_add ?_ ?_
  · exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (hx i))
  calc ∑ j ∈ Finset.univ.erase i, ‖⟪x i, x j⟫_𝕜‖ ^ 2
      ≤ (Finset.univ.erase i).card • α ^ 2 :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _)
          (hxα i j (Finset.ne_of_mem_erase hj).symm) 2
    _ = ((Fintype.card ι : ℝ) - 1) * α ^ 2 := by
        rw [nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **The Welch bound** for a family: `n` unit vectors with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` in a
space of finite dimension `d` satisfy `n ≤ d (1 + (n - 1) α²)`. The family must be nonempty: for
the empty family the right-hand side can be negative. -/
theorem card_le_finrank_mul_one_add_mul_sq [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Nonempty ι] {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) {α : ℝ}
    (hxα : ∀ i j, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ ≤ α) :
    (Fintype.card ι : ℝ) ≤ finrank 𝕜 E * (1 + ((Fintype.card ι : ℝ) - 1) * α ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h := sq_sum_norm_sq_le_finrank_mul_sum_sum_norm_inner_sq (𝕜 := 𝕜) x
  simp only [hx, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (sum_sum_norm_inner_sq_le_of_norm_inner_le (fun i ↦ (hx i).le) hxα) (Nat.cast_nonneg _))
  rw [sq, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' hN

end TauCeti
