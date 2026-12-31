/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Topology.Algebra.Module.Matrix
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Matrix exponentials acting on coordinate vectors

The exponential of the continuous linear map on a finite product agrees with
the action of the matrix exponential. This lets variation of constants for
bounded operators be used with matrix formulas for the flow.

A matrix also acts on families of vectors in any vector space. If it acts on a family by a scalar,
then its exponential acts by the exponential of the scalar.
-/

open NormedSpace

namespace Matrix

/-- Taking the exponential commutes with the action of a matrix on the coordinate space. -/
public theorem mulVecCLM_exp {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : (exp A).mulVecCLM = exp A.mulVecCLM := by
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  simpa only [LinearMap.toMatrix_eq_toMatrix', toLinearMap_mulVecCLM, toMatrix'_mulVecLin]
    using (ContinuousLinearMap.toMatrix_exp (Pi.basisFun 𝕜 n) A.mulVecCLM).symm

/-- If a complex matrix `M` acts on a family `v` of vectors by the scalar `μ`, then its exponential
acts on `v` by `exp μ`. No topology on the vector space is needed. For a family of numbers this is
`Matrix.exp_mulVec_of_mulVec_eq_smul`. -/
public theorem sum_exp_smul_eq_of_sum_smul_eq {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] {M : Matrix ι ι ℂ} {v : ι → W} {μ : ℂ}
    (h : ∀ i, ∑ j, M i j • v j = μ • v i) (i : ι) :
    ∑ j, exp M i j • v j = Complex.exp μ • v i := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have hφ : M *ᵥ (fun j ↦ φ (v j)) = μ • fun j ↦ φ (v j) := funext fun i ↦ by
    simpa [mulVec, dotProduct] using congrArg φ (h i)
  have := congrFun (exp_mulVec_of_mulVec_eq_smul hφ) i
  rw [map_sub, sub_eq_zero]
  simpa [mulVec, dotProduct, Complex.exp_eq_exp_ℂ] using this

end Matrix
