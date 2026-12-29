/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Analytic.Order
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

For matrices, Cramer's rule bounds orders of vanishing: if `A` and `c` are analytic at `z₀` and all
entries of `A *ᵥ c` vanish at `z₀` to a higher order than `det A`, then `c z₀ = 0`
(`AnalyticAt.apply_eq_zero_of_analyticOrderAt_det_lt`).
-/

public section

open Module

/-- If the determinant of an analytic matrix function `A` has order less than `n` at `z₀`, while all
entries of `A *ᵥ c` have order at least `n` there, then the analytic vector function `c` vanishes
at `z₀`. -/
theorem AnalyticAt.apply_eq_zero_of_analyticOrderAt_det_lt {𝕜 ι : Type*}
    [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {A : 𝕜 → Matrix ι ι 𝕜} {c : 𝕜 → ι → 𝕜}
    {z₀ : 𝕜} {n : ℕ} (hA : ∀ i j, AnalyticAt 𝕜 (fun z ↦ A z i j) z₀)
    (hc : ∀ i, AnalyticAt 𝕜 (fun z ↦ c z i) z₀)
    (hdet : analyticOrderAt (fun z ↦ (A z).det) z₀ < n)
    (h : ∀ i, n ≤ analyticOrderAt (fun z ↦ (A z).mulVec (c z) i) z₀) : c z₀ = 0 := by
  funext i
  by_contra hi
  -- Cramer's rule: `det A * c i` is a combination of the entries of `A *ᵥ c`.
  have hcramer (z : 𝕜) : (A z).det * c z i = ∑ j, (A z).adjugate i j * (A z).mulVec (c z) j := by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← Matrix.one_mulVec (c z), ← Matrix.smul_mulVec,
      ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
  have hO : (fun z ↦ (A z).det * c z i) =O[nhds z₀] fun z ↦ (z - z₀) ^ n := by
    simp_rw [hcramer]
    refine Asymptotics.IsBigO.fun_sum fun j _ ↦ ?_
    simpa using ((AnalyticAt.matrix_adjugate hA i j).continuousAt.isBigO_one 𝕜).mul
      ((AnalyticAt.matrix_mulVec_apply hA hc j).natCast_le_analyticOrderAt_iff_isBigO.1 (h j))
  -- Since `c i` does not vanish at `z₀`, the product `det A * c i` has the order of `det A`.
  have hdet' := AnalyticAt.matrix_det hA
  have hmul := analyticOrderAt_mul hdet' (hc i)
  rw [(hc i).analyticOrderAt_eq_zero.2 hi, add_zero] at hmul
  refine hdet.not_ge ?_
  rw [← hmul]
  exact (hdet'.mul (hc i)).natCast_le_analyticOrderAt_iff_isBigO.2 hO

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
