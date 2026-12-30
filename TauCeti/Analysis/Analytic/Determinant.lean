/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Topology.Algebra.Module.FiniteDimension.ToMatrix

/-!
# Cramer's rule for operators on finite-dimensional spaces

On a finite-dimensional normed space `W` over a complete nontrivially normed field `𝕜`, Cramer's
rule `A⁻¹ = (det A)⁻¹ • adj A` transfers to operators: there is an analytic map `adj` on
`W →L[𝕜] W` with `f * adj f = det f • 1 = adj f * f` and `Ring.inverse f = (det f)⁻¹ • adj f` for
every operator `f`, invertible or not
(`ContinuousLinearMap.exists_analyticAt_ringInverse_eq_inv_det_smul`). In a basis, `adj f` is the
operator of the adjugate matrix of `f`, whose entries are polynomials in the matrix entries of `f`.
At a non-invertible `f` both sides of the inverse formula vanish, because `det f = 0` and
`Ring.inverse f = 0`.

The determinant itself is smooth, hence analytic, on `W →L[𝕜] W`
(`ContinuousLinearMap.contDiff_det`). Consequently, for an analytic family `z ↦ M z` of such
operators, `z ↦ Ring.inverse (M z)` is an analytic family divided by the analytic scalar
`z ↦ det (M z)`. This is how a finite-dimensional reduction shows that inverses of analytic operator
families are meromorphic.
-/

public section

open Module

namespace ContinuousLinearMap

variable {𝕜 W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

open scoped Matrix.Norms.Elementwise in
/-- **Cramer's rule for operators.** On a finite-dimensional space there is an analytic map `adj`
of operators satisfying the adjugate identities `f * adj f = det f • 1 = adj f * f`, and hence
`Ring.inverse f = (det f)⁻¹ • adj f`, for every operator `f`: in a basis, `adj f` is the operator
of the adjugate matrix of `f`. -/
theorem exists_analyticAt_ringInverse_eq_inv_det_smul :
    ∃ adj : (W →L[𝕜] W) → W →L[𝕜] W, (∀ f, AnalyticAt 𝕜 adj f) ∧
      (∀ f : W →L[𝕜] W, f * adj f = f.det • 1) ∧ (∀ f : W →L[𝕜] W, adj f * f = f.det • 1) ∧
      ∀ f : W →L[𝕜] W, Ring.inverse f = f.det⁻¹ • adj f := by
  -- In the matrix coordinates `e` of a basis `b`, `adj` is the adjugate matrix.
  let b := Module.finBasis 𝕜 W
  let e := toMatrixCLE b
  refine ⟨fun f ↦ e.symm (toMatrixCLM b f).adjugate, fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_,
    fun f ↦ ?_⟩
  · exact (e.symm : Matrix _ _ 𝕜 →L[𝕜] W →L[𝕜] W).analyticAt _ |>.comp <|
      TauCeti.analyticAt_matrix_iff.2 <| AnalyticAt.matrix_adjugate fun i j ↦
        ((toMatrixCLM b).analyticAt f).matrix_apply i j
  all_goals apply e.injective
  · simp only [e, toMatrixCLE_apply, mul_def, toMatrixCLM_comp, toMatrixCLM_toMatrixCLE_symm,
      Matrix.mul_adjugate, map_smul, toMatrixCLM_one, det_toMatrixCLM]
  · simp only [e, toMatrixCLE_apply, mul_def, toMatrixCLM_comp, toMatrixCLM_toMatrixCLE_symm,
      Matrix.adjugate_mul, map_smul, toMatrixCLM_one, det_toMatrixCLM]
  · simp only [e, toMatrixCLE_apply, ringInverse_eq_inverse, toMatrixCLM_inverse, Matrix.inv_def,
      map_smul, toMatrixCLM_toMatrixCLE_symm, det_toMatrixCLM, Ring.inverse_eq_inv]

end ContinuousLinearMap
