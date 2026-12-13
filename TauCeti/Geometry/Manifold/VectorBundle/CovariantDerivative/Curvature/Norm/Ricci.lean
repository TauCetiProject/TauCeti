/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic

/-!
# Ricci contraction of the Riemann curvature tensor

The orthonormal trace formula bounds Ricci curvature by the dimension times the full
Riemann curvature norm, with the tangent lengths of both arguments retained.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The full curvature norm of a smooth connection controls its Ricci contraction. -/
theorem abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm
    (x : M) (v w : TangentSpace I x) :
    |cov.ricciTensor x v w| ≤ Module.finrank ℝ E * cov.riemannCurvatureNorm x * ‖v‖ * ‖w‖ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.ricciTensor_eq_sum_inner x b v w]
  calc
    _ ≤ ∑ i, |⟪b i, cov.curvatureTensor x (b i) v w⟫| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        cov.riemannCurvatureNorm x * ‖v‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [riemannCurvatureTensor_apply, real_inner_comm, b.orthonormal.1 i, mul_one]
        using cov.abs_riemannCurvatureTensor_le x (b i) v w (b i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        VectorBundle.finrank_eq ℝ E (TangentSpace I) x, mul_assoc]

end CovariantDerivative
