/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Ricci estimates from the Riemann curvature norm

Tracing the Riemann curvature tensor over an orthonormal basis bounds Ricci and the
inner-product contraction of two raised Ricci endomorphism evaluations.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M
local notation "A" => cov.ricciEndomorphism g

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- Tracing the curvature over an orthonormal basis bounds each Ricci evaluation. -/
theorem abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm (x : M) (u v : TangentSpace I x) :
    |cov.ricciTensor x u v| ≤ Module.finrank ℝ E * cov.riemannCurvatureNorm x * ‖u‖ * ‖v‖ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b]
  calc
    _ ≤ ∑ i, |cov.riemannCurvatureTensor x (b i) u v (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        cov.riemannCurvatureNorm x * ‖u‖ * ‖v‖ :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa only [b.orthonormal.1, mul_one] using
          cov.abs_riemannCurvatureTensor_le x (b i) u v (b i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        TauCeti.finrank_tangentSpace]
      ring

/-- The pairing of the raised Ricci endomorphism with itself is controlled by the curvature
norm squared. -/
theorem abs_inner_ricciEndomorphism_le (x : M) (u v : TangentSpace I x) :
    |⟪A x u, A x v⟫| ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * cov.riemannCurvatureNorm x ^ 2 * ‖u‖ * ‖v‖ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let C := Module.finrank ℝ E * cov.riemannCurvatureNorm x
  have heq : ⟪A x u, A x v⟫ = ∑ i, cov.ricciTensor x u (b i) *
      cov.ricciTensor x v (b i) := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (A x v) (b i), cov.inner_ricciEndomorphism_ofRiemannianBundle,
      cov.inner_ricciEndomorphism_ofRiemannianBundle]
  rw [heq]
  calc
    _ ≤ ∑ i, |cov.ricciTensor x u (b i) * cov.ricciTensor x v (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)), (C * ‖u‖) * (C * ‖v‖) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hu := cov.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x u (b i)
      have hv := cov.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x v (b i)
      simp only [b.orthonormal.1, mul_one] at hu hv
      rw [abs_mul]
      exact mul_le_mul hu hv (abs_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cov.riemannCurvatureNorm_nonneg x))
          (norm_nonneg _))
    _ = _ := by
      simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        TauCeti.finrank_tangentSpace]
      ring

end CovariantDerivative
