/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Ricci

/-!
# Ricci bounds from the Riemann curvature norm

The orthonormal trace formula bounds Ricci curvature by the dimension times the full
Riemann curvature norm, with the tangent lengths of both arguments retained. Tracing once more
bounds the scalar curvature by the square of the dimension times the full curvature norm.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The full Riemann curvature norm controls every evaluation of its Ricci contraction. -/
theorem abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm
    (x : M) (v w : TangentSpace I x) :
    |g.ricciTensor x v w| ≤ Module.finrank ℝ E * g.riemannCurvatureNorm x *
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm (u : TangentSpace I x) : Real.sqrt (g.inner x u u) = ‖u‖ := by
    rw [← g.norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [g.ricciTensor_def, g.riemannCurvatureNorm_def, hnorm v, hnorm w]
  exact (leviCivitaConnection I M).abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x v w

/-- The full Riemann curvature norm controls the scalar curvature: `|R| ≤ n² |Rm|` in
dimension `n`. -/
theorem abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm (x : M) :
    |g.scalarCurvature x| ≤ Module.finrank ℝ E ^ 2 * g.riemannCurvatureNorm x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hunit (i) : Real.sqrt (g.inner x (b i) (b i)) = 1 := by
    rw [← g.norm_sq, Real.sqrt_sq (norm_nonneg _), b.norm_eq_one]
  rw [g.scalarCurvature_eq_sum_ricciTensor x b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦
    g.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x (b i) (b i)).trans_eq ?_
  simp [hunit, TauCeti.finrank_tangentSpace, sq, mul_assoc]

end Bundle.ContMDiffRiemannianMetric
