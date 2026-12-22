/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Polynomial Gaussians as Schwartz functions

For a positive definite real matrix `M` indexed by a finite type `ι` and a complex polynomial `P`
in the coordinates of `ℝ^ι`, the function `v ↦ P(v) exp (-vᵀMv/2)` is a Schwartz function on
`EuclideanSpace ℝ ι`.

Writing `M = Bᵀ B` with `B` invertible gives `vᵀMv = ‖B v‖²`. The function is therefore the
Gaussian `SchwartzMap.gaussian`, composed with the linear equivalence `B` and multiplied by `P`,
which has temperate growth.

## Main results

* `Matrix.PosDef.exists_schwartzMap_eq_eval_mul_cexp`: polynomial Gaussians are Schwartz functions.
-/

public section

open Complex MvPolynomial
open scoped Matrix SchwartzMap

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}

/-- For a positive definite real matrix `M` and a complex polynomial `P`, the function
`v ↦ P(v) exp (-vᵀMv/2)` is a Schwartz function. -/
theorem exists_schwartzMap_eq_eval_mul_cexp (hM : M.PosDef) (P : MvPolynomial ι ℂ) :
    ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), ∀ x : EuclideanSpace ℝ ι,
      f x = eval (fun i ↦ (x i : ℂ)) P * cexp (-((x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) : ℝ) : ℂ) / 2) := by
  classical
  -- Write `M = Bᵀ B` with `B` invertible, so that `vᵀMv = ‖B v‖²`.
  obtain ⟨B, hB, rfl⟩ : ∃ B : Matrix ι ι ℝ, IsUnit B ∧ M = star B * B := by
    open scoped Matrix.Norms.L2Operator MatrixOrder in
    exact CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hM.isStrictlyPositive
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι,
      ∀ x, A x = toEuclideanCLM (𝕜 := ℝ) B x :=
    ⟨ContinuousLinearEquiv.unitsEquiv ℝ _
      (Units.map (toEuclideanCLM (n := ι) (𝕜 := ℝ)).toMonoidHom hB.unit), fun _ ↦ by
        simp [ContinuousLinearEquiv.unitsEquiv_apply]⟩
  have hP : (fun x : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (x i : ℂ)) P).HasTemperateGrowth := by
    simpa using Function.HasTemperateGrowth.mvPolynomial_eval_basis_repr (𝕜 := ℂ)
      (EuclideanSpace.basisFun ι ℝ).toBasis P
  refine ⟨SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (x i : ℂ)) P)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A
      (SchwartzMap.gaussian (b := 1 / 2) (by norm_num))), fun x ↦ ?_⟩
  have hnorm : ‖A x‖ ^ 2 = x.ofLp ⬝ᵥ ((star B * B) *ᵥ x.ofLp) := by
    rw [hA, ← real_inner_self_eq_norm_sq, inner_toEuclideanCLM]
    simp [star_eq_conjTranspose, dotProduct_mulVec, vecMul_transpose, ← vecMul_vecMul]
  rw [SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.gaussian_apply, ← hnorm]
  congr 2
  push_cast
  ring

end Matrix.PosDef
