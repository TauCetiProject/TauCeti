/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Pinching
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Regularity
import TauCeti.LinearAlgebra.BilinearMap.Sum

/-!
# Quadratic consequences of nonnegative curvature operator

For a metric-compatible connection, nonnegative curvature on the exterior square implies
nonnegative Ricci curvature and nonnegative contractions against arbitrary ordered-pair arrays.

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
  [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

variable {cov}

/-- The Ricci quadratic in any finite list of tangent vectors is nonnegative under
nonnegative curvature operator. -/
theorem IsMetricCompatible.sum_ricciTensor_mul_nonneg
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (hop : ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
      0 ≤ ⟪cov.curvatureEndomorphism hcov x z, z⟫)
    {ι : Type*} [Fintype ι] (b : ι → TangentSpace I x) (W : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) * W i * W j := by
  have h : 0 ≤ cov.ricciTensor x (∑ i, W i • b i) (∑ i, W i • b i) := by
    simpa only [zero_mul, mul_zero] using
      cov.le_ricciTensor_self_of_le_curvatureEndomorphism hcov x (α := 0)
        (fun z ↦ by simpa only [zero_mul] using hop z) (∑ i, W i • b i)
  simp only [LinearMap.apply_sum_smul_sum_smul, smul_eq_mul] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- The full coefficient contraction is nonnegative when the curvature operator
is nonnegative. The coefficient array need not be skew, since its symmetric part cancels in
the exterior square. -/
theorem IsMetricCompatible.sum_curvatureFourTensor_mul_nonneg
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (hop : ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
      0 ≤ ⟪cov.curvatureEndomorphism hcov x z, z⟫)
    {ι : Type*} [Fintype ι] (b : ι → TangentSpace I x) (U : ι → ι → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, cov.curvatureFourTensor x ![b i, b j, b k, b l] *
      U i j * U k l := by
  let z := ∑ a : ι × ι, U a.1 a.2 • exteriorPower.ιMulti ℝ 2 ![b a.1, b a.2]
  let B : LinearMap.BilinForm ℝ (⋀[ℝ]^2 (TangentSpace I x)) :=
    (innerₗ _).comp (cov.curvatureEndomorphism hcov x)
  have hB (a c : ⋀[ℝ]^2 (TangentSpace I x)) : B a c =
      ⟪cov.curvatureEndomorphism hcov x a, c⟫ := by
    simp only [B, LinearMap.comp_apply, innerₗ_apply_apply]
  have h := hop z
  rw [← hB] at h
  dsimp only [z] at h
  rw [LinearMap.apply_sum_smul_sum_smul] at h
  simp only [smul_eq_mul, Fintype.sum_prod_type, hB,
    cov.inner_curvatureEndomorphism_ιMulti_eq_curvatureFourTensor hcov x,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
  ring

end CovariantDerivative
