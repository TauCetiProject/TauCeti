/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Analytic determinants and Cramer's rule for operators on finite-dimensional spaces

On a finite-dimensional normed space `W` over a complete nontrivially normed field `𝕜`, the
determinant `ContinuousLinearMap.det` is a polynomial in the matrix entries of an operator, which
are analytic functions of the operator (`ContinuousLinearMap.analyticAt_toMatrix_apply`), so it is
an analytic function on `W →L[𝕜] W` (`ContinuousLinearMap.analyticAt_det`). Cramer's rule
`A⁻¹ = (det A)⁻¹ • adj A` transfers to operators: there is an analytic map `adj` on `W →L[𝕜] W`
with `f * adj f = det f • 1 = adj f * f` and `Ring.inverse f = (det f)⁻¹ • adj f` for every
operator `f`, invertible or not
(`ContinuousLinearMap.exists_analyticAt_ringInverse_eq_inv_det_smul`). At a non-invertible `f`
both sides vanish, because `det f = 0` and `Ring.inverse f = 0`.

Consequently, for an analytic family `z ↦ M z` of such operators, `z ↦ Ring.inverse (M z)` is an
analytic family divided by the analytic scalar `z ↦ det (M z)`. This is how a finite-dimensional
reduction shows that inverses of analytic operator families are meromorphic.
-/

public section

open Module

namespace ContinuousLinearMap

variable {𝕜 W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- The matrix entries `b.repr (f (b j)) i` of an operator in a basis are analytic functions of the
operator. -/
theorem analyticAt_toMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι 𝕜 W) (f : W →L[𝕜] W) (i j : ι) :
    AnalyticAt 𝕜 (fun g : W →L[𝕜] W ↦ LinearMap.toMatrix b b (g : W →ₗ[𝕜] W) i j) f := by
  simp_rw [LinearMap.toMatrix_apply, ← Basis.coord_apply]
  exact ((LinearMap.toContinuousLinearMap (b.coord i)).comp
    (ContinuousLinearMap.apply 𝕜 W (b j))).analyticAt f

/-- The determinant of an operator on a finite-dimensional space is an analytic function of the
operator. -/
theorem analyticAt_det (f : W →L[𝕜] W) : AnalyticAt 𝕜 (fun g : W →L[𝕜] W ↦ g.det) f := by
  let b := Module.finBasis 𝕜 W
  simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  exact AnalyticAt.matrix_det fun i j ↦ analyticAt_toMatrix_apply b f i j

/-- **Cramer's rule for operators.** On a finite-dimensional space there is an analytic map `adj`
of operators satisfying the adjugate identities `f * adj f = det f • 1 = adj f * f`, and hence
`Ring.inverse f = (det f)⁻¹ • adj f`, for every operator `f`: in a basis, `adj f` is the operator
of the adjugate matrix of `f`. -/
theorem exists_analyticAt_ringInverse_eq_inv_det_smul :
    ∃ adj : (W →L[𝕜] W) → W →L[𝕜] W, (∀ f, AnalyticAt 𝕜 adj f) ∧
      (∀ f : W →L[𝕜] W, f * adj f = f.det • 1) ∧ (∀ f : W →L[𝕜] W, adj f * f = f.det • 1) ∧
      ∀ f : W →L[𝕜] W, Ring.inverse f = f.det⁻¹ • adj f := by
  let b := Module.finBasis 𝕜 W
  let A : (W →L[𝕜] W) → Matrix (Fin (finrank 𝕜 W)) (Fin (finrank 𝕜 W)) 𝕜 :=
    fun g ↦ LinearMap.toMatrix b b (g : W →ₗ[𝕜] W)
  let E : Fin (finrank 𝕜 W) → Fin (finrank 𝕜 W) → W →L[𝕜] W :=
    fun i j ↦ LinearMap.toContinuousLinearMap (Matrix.toLin b b (Matrix.single i j 1))
  let adj : (W →L[𝕜] W) → W →L[𝕜] W :=
    fun g ↦ LinearMap.toContinuousLinearMap (Matrix.toLin b b (A g).adjugate)
  -- Expanding the adjugate in the matrix units exhibits `adj` as a finite sum of analytic scalars
  -- times fixed operators.
  have hadj : adj = fun g ↦ ∑ i, ∑ j, (A g).adjugate i j • E i j := by
    funext g
    simp only [adj]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (A g).adjugate]
    simp only [map_sum, E, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hmul : ∀ g : W →L[𝕜] W, g * adj g = g.det • 1 ∧ adj g * g = g.det • 1 := by
    intro g
    constructor <;>
    · apply ContinuousLinearMap.coe_injective
      apply (LinearMap.toMatrix b b).injective
      simp only [adj, A, ContinuousLinearMap.toLinearMap_mul, LinearMap.toMatrix_mul,
        LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix_toLin, Matrix.mul_adjugate,
        Matrix.adjugate_mul, LinearMap.det_toMatrix, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_one, map_smul, LinearMap.toMatrix_one,
        ContinuousLinearMap.det]
  refine ⟨adj, fun f ↦ ?_, fun f ↦ (hmul f).1, fun f ↦ (hmul f).2, fun f ↦ ?_⟩
  · rw [hadj]
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    exact (AnalyticAt.matrix_adjugate (fun k l ↦ analyticAt_toMatrix_apply b f k l) i j).smul
      analyticAt_const
  · by_cases hf : f.det = 0
    · rw [hf, inv_zero, zero_smul, Ring.inverse_non_unit]
      rw [f.isUnit_iff_isUnit_det, hf]
      exact not_isUnit_zero
    · have hu : IsUnit f := f.isUnit_iff_isUnit_det.2 (Ne.isUnit hf)
      calc Ring.inverse f = Ring.inverse f * (f * (f.det⁻¹ • adj f)) := by
            rw [mul_smul_comm, (hmul f).1, smul_smul, inv_mul_cancel₀ hf, one_smul, mul_one]
        _ = f.det⁻¹ • adj f := Ring.inverse_mul_cancel_left f _ hu

end ContinuousLinearMap
