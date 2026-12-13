/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Matrix.MatrixFunction
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm
import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block
import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# The Cauchy integral formula for matrix functions

For a function `f` holomorphic on a disc and continuous on its closure, and a complex matrix `A`
with its spectrum in the disc, the matrix function `f(A)` (`TauCeti.matrixFunction`) is the
entrywise contour integral `(2πi)⁻¹ ∮ f(z) (z I - A)⁻¹ dz` over the boundary circle
(`TauCeti.matrixFunction_eq_circleIntegral`).

The proof goes through the Jordan form `A = Z J Z⁻¹`. The resolvent of a Jordan block `J_k(μ)` is
the upper triangular Toeplitz matrix of the powers `(z - μ)⁻¹ ^ (j + 1)`
(`TauCeti.inv_smul_one_sub_jordanBlock_apply`), so the Cauchy formula for derivatives gives the
Toeplitz matrix of the jet of `f` at `μ`, which is `f(J_k(μ))`
(`TauCeti.circleIntegral_mul_inv_smul_one_sub_jordanBlock`). The resolvent of `A` is
`Z (z I - J)⁻¹ Z⁻¹`, block by block, and entrywise circle integrals commute with these operations.

## Main results

* `TauCeti.inv_smul_one_sub_jordanBlock_apply`: the resolvent of a Jordan block.
* `TauCeti.inv_smul_one_sub_conj_reindex_blockDiagonal'`: the resolvent of a matrix in block
  diagonal form after a change of basis.
* `TauCeti.circleIntegral_mul_inv_smul_one_sub_jordanBlock`: the Cauchy integral at a Jordan
  block.
* `TauCeti.matrixFunction_eq_circleIntegral`: the Cauchy integral formula for `f(A)`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.11 and
  Thm. 1.12, p. 8.
* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015, Lemma 14.8,
  p. 358.
* The resolvent of a Jordan block follows B. Braams, `lean-NASC`,
  https://github.com/bjbraams/lean-NASC, file
  `NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`.
-/

public section

open Matrix Polynomial Complex Metric Real

namespace TauCeti

section Resolvent

variable {K : Type*} [Field K]

private theorem C_sub_X_mul_sum_eq (w : K) (hw : w ≠ 0) (k : ℕ) :
    (C w - X) * ∑ m ∈ Finset.range k, C (w⁻¹ ^ (m + 1)) * X ^ m = 1 - C (w⁻¹ ^ k) * X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ' w⁻¹ k]
    have : C w * C (w⁻¹ * w⁻¹ ^ k) = C (w⁻¹ ^ k) := by
      rw [← C_mul, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    linear_combination (X ^ k) * this

private theorem smul_one_sub_jordanBlock_mul_aeval {k : ℕ} {z μ : K} (h : z ≠ μ) :
    (z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ) *
      aeval (superdiagonalShift k : Matrix (Fin k) (Fin k) K)
        (∑ m ∈ Finset.range k, C ((z - μ)⁻¹ ^ (m + 1)) * X ^ m) = 1 := by
  have hzJ : z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ =
      aeval (superdiagonalShift k : Matrix (Fin k) (Fin k) K) (C (z - μ) - X) := by
    rw [jordanBlock_eq_algebraMap_add_superdiagonalShift, map_sub, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  rw [hzJ, ← map_mul, C_sub_X_mul_sum_eq _ (sub_ne_zero.2 h)]
  simp [superdiagonalShift_pow_self]

/-- Away from its eigenvalue, `z I - J_k(μ)` is invertible. -/
theorem isUnit_smul_one_sub_jordanBlock {k : ℕ} {z μ : K} (h : z ≠ μ) :
    IsUnit (z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ) :=
  (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (smul_one_sub_jordanBlock_mul_aeval h))

/-- **The resolvent of a Jordan block.** The inverse of `z I - J_k(μ)` is the upper triangular
Toeplitz matrix with entry `(z - μ)⁻¹ ^ (j - i + 1)` at `(i, j)` for `i ≤ j`. For `z = μ` both
sides vanish: `z I - J_k(μ)` is nilpotent, so its `Matrix.inv` is `0`, and `0⁻¹ = 0`. -/
theorem inv_smul_one_sub_jordanBlock_apply {k : ℕ} (z μ : K) (i j : Fin k) :
    (z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ)⁻¹ i j =
      if i ≤ j then (z - μ)⁻¹ ^ ((j : ℕ) - i + 1) else 0 := by
  rcases eq_or_ne z μ with rfl | h
  · rcases k with _ | k
    · exact i.elim0
    have hN : z • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) - jordanBlock (k + 1) z =
        -superdiagonalShift (k + 1) := by
      rw [jordanBlock_eq_algebraMap_add_superdiagonalShift, Algebra.algebraMap_eq_smul_one]
      abel
    rw [hN, nonsing_inv_apply_not_isUnit _ fun hu ↦
      (isNilpotent_superdiagonalShift (k + 1)).neg.not_isUnit ((isUnit_iff_isUnit_det _).2 hu)]
    simp
  rw [inv_eq_right_inv (smul_one_sub_jordanBlock_mul_aeval h), aeval_superdiagonalShift_apply]
  split_ifs with hij
  · simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hb
      simp at hb
      omega
  · rfl

/-- **The resolvent after a change of basis.** If `A = Z (⊕ₖ Jₖ) Z⁻¹` for an invertible `Z` and
blocks `Jₖ` with `z I - Jₖ` invertible, then `(z I - A)⁻¹ = Z (⊕ₖ (z I - Jₖ)⁻¹) Z⁻¹`. -/
theorem inv_smul_one_sub_conj_reindex_blockDiagonal' {n ι : Type*} [Fintype n] [DecidableEq n]
    [Finite ι] [DecidableEq ι] {m : ι → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    (e : (Σ k, m k) ≃ n) {Z : Matrix n n K} (hZ : IsUnit Z) (J : ∀ k, Matrix (m k) (m k) K)
    {z : K} (hJ : ∀ k, IsUnit (z • (1 : Matrix (m k) (m k) K) - J k)) :
    (z • (1 : Matrix n n K) - Z * reindex e e (blockDiagonal' J) * Z⁻¹)⁻¹ =
      Z * reindex e e (blockDiagonal' fun k ↦ (z • (1 : Matrix (m k) (m k) K) - J k)⁻¹) * Z⁻¹ := by
  have := Fintype.ofFinite ι
  have hZd := (isUnit_iff_isUnit_det Z).1 hZ
  have hsub : z • (1 : Matrix n n K) - Z * reindex e e (blockDiagonal' J) * Z⁻¹ =
      Z * reindex e e (blockDiagonal' (z • 1 - J)) * Z⁻¹ := by
    rw [blockDiagonal'_sub, blockDiagonal'_smul, blockDiagonal'_one, ← coe_reindexAlgEquiv K K e,
      map_sub, map_smul, map_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, mul_nonsing_inv Z hZd]
  have h1 : (z • 1 - J) * (fun k ↦ (z • (1 : Matrix (m k) (m k) K) - J k)⁻¹) = 1 :=
    funext fun k ↦ mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hJ k))
  refine inv_eq_right_inv ?_
  rw [hsub]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Z⁻¹ Z, nonsing_inv_mul Z hZd, Matrix.one_mul,
    ← Matrix.mul_assoc (reindex e e _), ← coe_reindexAlgEquiv K K e, ← map_mul,
    ← blockDiagonal'_mul]
  change Z * (reindexAlgEquiv K K e (blockDiagonal' ((z • 1 - J) *
    fun k ↦ (z • (1 : Matrix (m k) (m k) K) - J k)⁻¹)) * Z⁻¹) = 1
  rw [h1, blockDiagonal'_one, map_one, Matrix.one_mul, mul_nonsing_inv Z hZd]

end Resolvent

section CircleIntegral

/-- Entrywise circle integrals commute with multiplication by constant matrices. -/
theorem of_circleIntegral_mul_mul {l m o p : Type*} [Fintype m] [Fintype o] (Z : Matrix l m ℂ)
    (W : Matrix o p ℂ) {H : ℂ → Matrix m o ℂ} {c : ℂ} {R : ℝ}
    (hH : ∀ a b, CircleIntegrable (fun z ↦ H z a b) c R) :
    (of fun i j ↦ ∮ z in C(c, R), (Z * H z * W) i j) =
      Z * (of fun i j ↦ ∮ z in C(c, R), H z i j) * W := by
  ext i j
  have h : ∀ z, (Z * H z * W) i j = ∑ b, ∑ a, (Z i a * W b j) * H z a b := fun z ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hI : ∀ a b (w : ℂ), CircleIntegrable (fun z ↦ w * H z a b) c R := fun a b w ↦ by
    exact (hH a b).const_smul (a := w)
  simp only [of_apply, h]
  rw [circleIntegral.integral_fun_sum fun b _ ↦ CircleIntegrable.fun_sum _ fun a _ ↦ hI a b _]
  simp only [Matrix.mul_apply, of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [circleIntegral.integral_fun_sum fun a _ ↦ hI a b _]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [circleIntegral.integral_const_mul]; ring

/-- Entrywise circle integrals commute with reindexed block diagonal matrices. -/
theorem of_circleIntegral_reindex_blockDiagonal' {ι : Type*} [DecidableEq ι]
    {m : ι → Type*} {n : Type*} (e : (Σ k, m k) ≃ n)
    (H : ℂ → ∀ k, Matrix (m k) (m k) ℂ) (c : ℂ) (R : ℝ) :
    (of fun i j ↦ ∮ z in C(c, R), reindex e e (blockDiagonal' (H z)) i j) =
      reindex e e (blockDiagonal' fun k ↦ of fun i j ↦ ∮ z in C(c, R), H z k i j) := by
  ext i j
  simp only [of_apply, reindex_apply, submatrix_apply, blockDiagonal'_apply]
  by_cases h : (e.symm i).1 = (e.symm j).1
  · simp [h]
  · simp [h, circleIntegral]

/-- On a circle through no eigenvalue, the entries of `f(z) (z I - J_k(μ))⁻¹` are integrable
for `f` continuous on the circle. -/
theorem circleIntegrable_mul_inv_smul_one_sub_jordanBlock_apply {f : ℂ → ℂ} {c μ : ℂ} {R : ℝ}
    {k : ℕ} (hf : ContinuousOn f (sphere c |R|)) (hμ : μ ∉ sphere c |R|) (i j : Fin k) :
    CircleIntegrable
      (fun z ↦ f z * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock k μ)⁻¹ i j) c R := by
  simp only [inv_smul_one_sub_jordanBlock_apply]
  refine ContinuousOn.circleIntegrable' (hf.mul ?_)
  split_ifs
  · refine ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h ↦ hμ ?_).pow _
    rwa [← sub_eq_zero.1 (show z - μ = 0 from h)]
  · exact continuousOn_const

/-- **The Cauchy integral at a Jordan block.** For `f` holomorphic on a disc and continuous on its
closure, and `μ` in the disc, `(2πi)⁻¹ ∮ f(z) (z I - J_k(μ))⁻¹ dz` (entrywise) is the Toeplitz
matrix of the jet of `f` at `μ`, that is `f(J_k(μ))`: the Cauchy formula for derivatives. -/
theorem circleIntegral_mul_inv_smul_one_sub_jordanBlock {f : ℂ → ℂ} {c μ : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hμ : μ ∈ ball c R) (k : ℕ) :
    (2 * π * I)⁻¹ • (of fun i j ↦ ∮ z in C(c, R),
        f z * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock k μ)⁻¹ i j) =
      jetToeplitz k fun j ↦ iteratedDeriv j f μ := by
  have hR := pos_of_mem_ball hμ
  have hc : ContinuousOn f (closedBall c R) := by
    simpa [closure_ball c hR.ne'] using hf.continuousOn
  ext i j
  rw [Matrix.smul_apply, of_apply, jetToeplitz_apply, circleIntegral.integral_congr hR.le
    (g := fun z ↦ if i ≤ j then (1 / (z - μ) ^ ((j : ℕ) - i + 1)) • f z else 0) fun z _ ↦ ?_]
  · split_ifs
    · rw [circleIntegral_one_div_sub_pow_smul_of_differentiable_on_off_countable _
        Set.countable_empty hμ hc fun z hz ↦ hf.differentiableAt isOpen_ball hz.1,
        smul_eq_mul, smul_eq_mul]
      field_simp
    · simp [circleIntegral]
  · simp only [inv_smul_one_sub_jordanBlock_apply]
    split_ifs <;> simp [mul_comm]

/-- **The Cauchy integral formula for matrix functions.** Let `f` be holomorphic on a disc and
continuous on its closure, and let the spectrum of `A` lie in the disc. Then `f(A)` is `(2πi)⁻¹`
times the entrywise contour integral of `f(z) (z I - A)⁻¹` over the boundary circle. -/
theorem matrixFunction_eq_circleIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hA : spectrum ℂ A ⊆ ball c R) :
    matrixFunction f A = (2 * π * I)⁻¹ •
      Matrix.of fun i j => ∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i j := by
  classical
  obtain ⟨p, m, μ, e, Z, hZ, hm, hAJ, hidx⟩ := exists_jordanForm A
  have hμ : ∀ k, μ k ∈ ball c R := fun k ↦ hA <| (jordanIndex_pos_iff A (μ k)).1 <| by
    rw [hidx]
    exact (hm k).trans_le (Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
  let H : ℂ → ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ := fun z k ↦
    f z • (z • (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) - jordanBlock (m k) (μ k))⁻¹
  have hint : (of fun i j ↦ ∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i j) =
      of fun i j ↦ ∮ z in C(c, R), (Z * reindex e e (blockDiagonal' (H z)) * Z⁻¹) i j := by
    ext i j
    simp only [of_apply]
    refine circleIntegral.integral_congr (pos_of_mem_ball (hμ (e.symm i).1)).le fun z hz ↦ ?_
    change (f z • (z • (1 : Matrix n n ℂ) - A)⁻¹) i j = _
    rw [hAJ, inv_smul_one_sub_conj_reindex_blockDiagonal' e hZ _ fun k ↦
      isUnit_smul_one_sub_jordanBlock fun h : z = μ k ↦
        (mem_ball.1 (hμ k)).ne (h ▸ mem_sphere.1 hz),
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← coe_reindexAlgEquiv ℂ ℂ e, ← map_smul,
      ← blockDiagonal'_smul]
    rfl
  have hH : ∀ a b, CircleIntegrable (fun z ↦ reindex e e (blockDiagonal' (H z)) a b) c R := by
    intro a b
    have hR := pos_of_mem_ball (hμ (e.symm a).1)
    simp only [reindex_apply, submatrix_apply, blockDiagonal'_apply]
    by_cases h : (e.symm a).1 = (e.symm b).1
    · simp only [h, ↓reduceDIte]
      have hs : sphere c |R| ⊆ closure (ball c R) := by
        rw [abs_of_pos hR, closure_ball c hR.ne']
        exact sphere_subset_closedBall
      exact circleIntegrable_mul_inv_smul_one_sub_jordanBlock_apply (hf.continuousOn.mono hs)
        (fun h ↦ (mem_ball.1 (hμ _)).ne (abs_of_pos hR ▸ mem_sphere.1 h)) _ _
    · simp only [h, ↓reduceDIte]
      exact circleIntegrable_const 0 c R
  rw [matrixFunction_def, primaryFunction_eq_conj_blockDiagonal A _ m μ e hZ hAJ, hint,
    of_circleIntegral_mul_mul _ _ hH, of_circleIntegral_reindex_blockDiagonal',
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← coe_reindexAlgEquiv ℂ ℂ e, ← map_smul,
    ← blockDiagonal'_smul]
  congr 4
  funext k
  exact (circleIntegral_mul_inv_smul_one_sub_jordanBlock hf (hμ k) (m k)).symm

end CircleIntegral

end TauCeti
