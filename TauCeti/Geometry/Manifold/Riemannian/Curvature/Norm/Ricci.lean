/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic

/-!
# Ricci bounds from the Riemann curvature norm

The orthonormal trace formula bounds Ricci curvature by the dimension times the full
Riemann curvature norm, with the tangent lengths of both arguments retained.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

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
  let cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hnorm (u : TangentSpace I x) : Real.sqrt (g.inner x u u) = ‖u‖ := by
    rw [← g.norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [g.ricciTensor_def, g.riemannCurvatureNorm_def, hnorm v, hnorm w,
    cov.ricciTensor_eq_sum_inner x b v w]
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
        VectorBundle.finrank_eq ℝ E (TangentSpace I) x, mul_assoc, cov]

end Bundle.ContMDiffRiemannianMetric
