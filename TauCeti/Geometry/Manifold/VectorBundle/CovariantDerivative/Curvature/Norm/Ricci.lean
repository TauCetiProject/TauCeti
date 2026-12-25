/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic

/-!
# Ricci contraction of the Riemann curvature tensor

The orthonormal trace formula bounds Ricci curvature by the dimension times the full
Riemann curvature norm, with the tangent lengths of both arguments retained, and tracing once
more bounds the scalar curvature by the square of the dimension times the full curvature norm.
The pairing of two raised Ricci evaluations is bounded by the square of the dimension
times the squared full curvature norm and the lengths of both arguments.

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

/-- The full curvature norm of a smooth connection controls its scalar curvature: `|R| ≤ n² |Rm|`
in dimension `n`. -/
theorem abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm (x : M) :
    |cov.scalarCurvature x| ≤ Module.finrank ℝ E ^ 2 * cov.riemannCurvatureNorm x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.scalarCurvature_eq_sum x b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦
    cov.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x (b i) (b i)).trans_eq ?_
  simp [b.norm_eq_one, VectorBundle.finrank_eq ℝ E (TangentSpace I) x, sq, mul_assoc]

open TauCeti.Manifold

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M
local notation "A" => cov.ricciEndomorphism g

/-- The pairing of the raised Ricci endomorphism with itself is controlled by the curvature
norm squared. -/
theorem abs_inner_ricciEndomorphism_le (x : M) (u v : TangentSpace I x) :
    |⟪A x u, A x v⟫| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * cov.riemannCurvatureNorm x ^ 2 * ‖u‖ * ‖v‖ := by
  let C := Module.finrank ℝ E * cov.riemannCurvatureNorm x
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (cov.riemannCurvatureNorm_nonneg x)
  have bound (w : TangentSpace I x) : ‖A x w‖ ≤ C * ‖w‖ := by
    by_cases h : A x w = 0
    · rw [h, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    have hnorm := norm_nonneg (A x w)
    have hpair : |⟪A x w, A x w⟫| ≤ (C * ‖w‖) * ‖A x w‖ := by
      rw [cov.inner_ricciEndomorphism_ofRiemannianBundle]
      exact cov.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x w (A x w)
    rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (mul_nonneg hnorm hnorm)] at hpair
    exact le_of_mul_le_mul_right hpair (norm_pos_iff.mpr h)
  calc
    _ ≤ ‖A x u‖ * ‖A x v‖ := abs_real_inner_le_norm _ _
    _ ≤ (C * ‖u‖) * (C * ‖v‖) :=
      mul_le_mul (bound u) (bound v) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
    _ = _ := by dsimp [C]; ring

end CovariantDerivative
