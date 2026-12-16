/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Matrix.MatrixFunction
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Resolvent
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Block.Resolvent
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm
import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block
import TauCeti.MeasureTheory.Integral.Circle.Integral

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

* `TauCeti.circleIntegral_mul_inv_smul_one_sub_jordanBlock`: the Cauchy integral at a Jordan
  block.
* `TauCeti.matrixFunction_eq_circleIntegral`: the Cauchy integral formula for `f(A)`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.11 and
  Thm. 1.12, p. 8.
* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015, Lemma 14.8,
  p. 358.
-/

public section

open Matrix Complex Metric Real

namespace TauCeti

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
  · simp [h, circleIntegral.integral_zero]

/-- On a circle through no eigenvalue, the entries of `f(z) (z I - J_k(μ))⁻¹` are integrable
for `f` continuous on the circle. -/
theorem circleIntegrable_mul_inv_smul_one_sub_jordanBlock_apply {f : ℂ → ℂ} {c μ : ℂ} {R : ℝ}
    {k : ℕ} (hf : ContinuousOn f (sphere c |R|)) (hμ : μ ∉ sphere c |R|) (i j : Fin k) :
    CircleIntegrable
      (fun z ↦ f z * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock k μ)⁻¹ i j) c R := by
  simp only [inv_smul_one_sub_jordanBlock_apply]
  refine ContinuousOn.circleIntegrable' (hf.mul ?_)
  split_ifs
  · exact (ContinuousOn.inv₀ (f := fun z ↦ z - μ) (by fun_prop)
      fun z hz h ↦ hμ (sub_eq_zero.1 h ▸ hz)).pow _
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
    · rw [circleIntegral.integral_zero, smul_zero]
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
  -- The eigenvalues are not on the circle of integration.
  have hμ' (k) : μ k ∉ sphere c |R| := by
    rw [abs_of_pos (pos_of_mem_ball (hμ k))]
    exact fun h ↦ (mem_ball.1 (hμ k)).ne (mem_sphere.1 h)
  have hsmul (w : ℂ) (B : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ) :
      w • (Z * reindex e e (blockDiagonal' B) * Z⁻¹) =
        Z * reindex e e (blockDiagonal' (w • B)) * Z⁻¹ := by
    simp [blockDiagonal'_smul, submatrix_smul]
  set H : ℂ → ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ := fun z k ↦
    f z • (z • (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) - jordanBlock (m k) (μ k))⁻¹ with hH_def
  have hint : (of fun i j ↦ ∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i j) =
      of fun i j ↦ ∮ z in C(c, R), (Z * reindex e e (blockDiagonal' (H z)) * Z⁻¹) i j := by
    ext i j
    simp only [of_apply]
    have hR := pos_of_mem_ball (hμ (e.symm i).1)
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    rw [← abs_of_pos hR] at hz
    rw [← smul_eq_mul, ← Matrix.smul_apply, hAJ,
      inv_smul_one_sub_conj_reindex_blockDiagonal' e hZ _ fun k ↦
        isUnit_smul_one_sub_jordanBlock fun h : z = μ k ↦ hμ' k (h ▸ hz),
      hsmul, hH_def, Pi.smul_def]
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
        (hμ' _) _ _
    · simp only [h, ↓reduceDIte]
      exact circleIntegrable_const 0 c R
  rw [matrixFunction_def, primaryFunction_eq_conj_blockDiagonal A _ m μ e hZ hAJ, hint,
    of_circleIntegral_mul_mul _ _ hH, of_circleIntegral_reindex_blockDiagonal', hsmul]
  refine congrArg (fun B ↦ Z * reindex e e (blockDiagonal' B) * Z⁻¹) ?_
  funext k
  simp only [hH_def, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  exact (circleIntegral_mul_inv_smul_one_sub_jordanBlock hf (hμ k) (m k)).symm

end CircleIntegral

end TauCeti
