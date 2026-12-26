/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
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
  exact CovariantDerivative.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm
    (CovariantDerivative.leviCivitaConnection I M) x v w

/-- The full Riemann curvature norm controls the scalar curvature: `|R| ≤ n² |Rm|` in
dimension `n`. -/
theorem abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm (x : M) :
    |g.scalarCurvature x| ≤ Module.finrank ℝ E ^ 2 * g.riemannCurvatureNorm x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl, g.riemannCurvatureNorm_def]
  exact CovariantDerivative.abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm
    (CovariantDerivative.leviCivitaConnection I M) x

/-- Nonzero scalar curvature at a point implies positive full Riemann curvature norm there. -/
theorem riemannCurvatureNorm_pos_of_scalarCurvature_ne_zero {x : M}
    (hx : g.scalarCurvature x ≠ 0) : 0 < g.riemannCurvatureNorm x := by
  apply lt_of_le_of_ne (g.riemannCurvatureNorm_nonneg x)
  intro hz
  have h := g.abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm x
  rw [← hz, mul_zero] at h
  exact (abs_pos.2 hx).not_ge h

end Bundle.ContMDiffRiemannianMetric
