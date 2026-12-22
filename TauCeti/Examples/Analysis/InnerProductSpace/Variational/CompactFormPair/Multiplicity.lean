/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Multiplicity
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic

/-!
# Checks for the multiplicity of the eigenvalues in finite dimension

These are checks on the diagonal pairs `TauCeti.CompactFormPairExamples.diagPair d` on `𝕜ⁿ`, with
`j = id` and form `diag(d₀, …, d_{n-1})`.

* `diag(1, 1, 3)` on `𝕜³`: the eigenvalue `1` is double
  (`TauCeti.CompactFormPairExamples.finrank_formEigenspace_one_diagPair_one_one_three`), the
  eigenvalue `3` is simple
  (`TauCeti.CompactFormPairExamples.finrank_formEigenspace_three_diagPair_one_one_three`), and the
  eigenspace at `1` is the plane `x₂ = 0`
  (`TauCeti.CompactFormPairExamples.mem_formEigenspace_one_diagPair_one_one_three_iff`).
* `diag(1, 3)` on `ℝ²` (`TauCeti.CompactFormPairExamples.formSolutionOperator_diagPair_one_three`):
  the solution operator has eigenvalues `1` and `1/3`, the inverses of the eigenvalues `1` and `3`.
-/

public section

noncomputable section

open RCLike Set TauCeti.VariationalExamples
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.CompactFormPairExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The eigenvalue `1` of `diag(1, 1, 3)` is double. -/
theorem finrank_formEigenspace_one_diagPair_one_one_three :
    Module.finrank 𝕜 ((diagPair (𝕜 := 𝕜) ![1, 1, 3]).formEigenspace 1) = 2 := by
  have h : {k | (![1, 1, 3] : Fin 3 → ℝ) k = 1} = {0, 1} := by
    ext k
    fin_cases k <;> norm_num
  rw [CompactFormPair.finrank_formEigenspace_eq_ncard
    (b := (EuclideanSpace.basisFun (Fin 3) 𝕜).toHilbertBasis) (by simp)
    (single_mem_formEigenspace_diagPair _), h, ncard_pair (by decide)]

/-- The eigenvalue `3` of `diag(1, 1, 3)` is simple. -/
theorem finrank_formEigenspace_three_diagPair_one_one_three :
    Module.finrank 𝕜 ((diagPair (𝕜 := 𝕜) ![1, 1, 3]).formEigenspace 3) = 1 := by
  have h : {k | (![1, 1, 3] : Fin 3 → ℝ) k = 3} = {2} := by
    ext k
    fin_cases k <;> norm_num
  rw [CompactFormPair.finrank_formEigenspace_eq_ncard
    (b := (EuclideanSpace.basisFun (Fin 3) 𝕜).toHilbertBasis) (by simp)
    (single_mem_formEigenspace_diagPair _), h, ncard_singleton]

/-- The eigenspace of `diag(1, 1, 3)` at the double eigenvalue `1` is the plane `x₂ = 0`. -/
theorem mem_formEigenspace_one_diagPair_one_one_three_iff {v : EuclideanSpace 𝕜 (Fin 3)} :
    v ∈ (diagPair (𝕜 := 𝕜) ![1, 1, 3]).formEigenspace 1 ↔ v 2 = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ CompactFormPair.mem_formEigenspace.2 fun w ↦ ?_⟩
  · have h := CompactFormPair.inner_inclusion_eq_zero_of_mem_formEigenspace
      (lam := (![1, 1, 3] : Fin 3 → ℝ) 2) (by norm_num)
      (single_mem_formEigenspace_diagPair _ 2) hv
    simpa [EuclideanSpace.inner_single_left] using h
  · rw [diagPair_form, diagForm_apply_eq_sum]
    simp [Fin.sum_univ_three, hv, PiLp.inner_apply, mul_comm]

/-- The form `diag(1, 3)` on `ℝ²` is coercive; it is the shifted form with `α = 0`. -/
theorem isCoercive_diagPair_one_three :
    IsCoercive ((diagPair (𝕜 := ℝ) ![1, 3]).shift 0).form := by
  refine ⟨1, one_pos, fun u ↦ ?_⟩
  rw [CompactFormPair.shift_zero, diagPair_form, diagForm_apply_eq_sum, one_mul, ← sq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    conj_trivial, ofReal_real_eq_id, id]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- **The solution operator of `diag(1, 3)` on `ℝ²`** has eigenvalue `1` at `e₀` and `1/3` at `e₁`,
the inverses of the eigenvalues `1` and `3`. -/
theorem formSolutionOperator_diagPair_one_three :
    isCoercive_diagPair_one_three.formSolutionOperator (diagPair ![1, 3]).inclusion
        (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      isCoercive_diagPair_one_three.formSolutionOperator (diagPair ![1, 3]).inclusion
        (EuclideanSpace.single 1 1) = (3 : ℝ)⁻¹ • EuclideanSpace.single 1 1 := by
  have h (i : Fin 2) : isCoercive_diagPair_one_three.formSolutionOperator
      (diagPair ![1, 3]).inclusion (EuclideanSpace.single i 1) =
        ((![1, 3] : Fin 2 → ℝ) i + 0)⁻¹ • EuclideanSpace.single i 1 := by
    rw [← ContinuousLinearMap.coe_coe, ← Module.End.mem_eigenspace_iff,
      CompactFormPair.eigenspace_formSolutionOperator_shift]
    exact ⟨_, single_mem_formEigenspace_diagPair _ i, by simp⟩
  exact ⟨by simpa using h 0, by simpa using h 1⟩

end TauCeti.CompactFormPairExamples
