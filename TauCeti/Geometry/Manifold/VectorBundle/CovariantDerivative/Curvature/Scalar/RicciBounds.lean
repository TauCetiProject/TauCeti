/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Positive
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Scalar and Ricci curvature bounds

The squared scalar curvature is bounded by the dimension times the squared Ricci norm.
The trace of the Ricci tensor bounds its quadratic form when Ricci curvature is nonnegative.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Positive Ricci curvature in positive tangent dimension gives positive scalar curvature. -/
theorem scalarCurvature_pos_of_ricciTensor_pos (x : M)
    (hdim : 0 < Module.finrank ℝ E)
    (hRic : ∀ v : TangentSpace I x, v ≠ 0 → 0 < cov.ricciTensor x v v) :
    0 < cov.scalarCurvature x := by
  have hdim' : 0 < Module.finrank ℝ (TangentSpace I x) := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I x))) := ⟨⟨0, hdim'⟩⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.scalarCurvature_eq_sum x b]
  exact Finset.sum_pos (fun i _ ↦ hRic (b i) (b.toBasis.ne_zero i)) Finset.univ_nonempty

/-- The squared scalar curvature is bounded by the dimension times the sum of the squared
Ricci coefficients in an orthonormal basis. -/
theorem scalarCurvature_sq_le_finrank_mul_sum_ricciTensor_sq {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.scalarCurvature x ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
      ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2 := by
  simpa only [cov.scalarCurvature_apply, TauCeti.finrank_tangentSpace] using
    LinearMap.BilinMap.metricTrace_sq_le_finrank_mul_sum_sq (cov.ricciTensor x) b

/-- Twice the sum of the squared Ricci coefficients bounds the scalar reaction
`(2 / n) * R²`, with the usual division convention in dimension zero. -/
theorem two_div_finrank_mul_scalarCurvature_sq_le {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (2 / Module.finrank ℝ E) * cov.scalarCurvature x ^ 2 ≤
      2 * ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2 := by
  simpa only [cov.scalarCurvature_apply, TauCeti.finrank_tangentSpace] using
    LinearMap.BilinMap.two_div_finrank_mul_metricTrace_sq_le (cov.ricciTensor x) b

end CovariantDerivative

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Nonnegative Ricci curvature at a point implies nonnegative scalar curvature and bounds
each Ricci quadratic value by the scalar curvature times the squared length of the vector. -/
theorem ricci_bounds_of_ricci_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (hnonneg :
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      ∀ v, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    0 ≤ g.scalarCurvature x ∧
      ∀ v : TangentSpace I x,
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) ≤
        g.scalarCurvature x * g.inner x v v := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) := cov.ricciTensor x
  have htr : LinearMap.BilinMap.metricTrace B = g.scalarCurvature x := by
    rw [g.scalarCurvature_def, CovariantDerivative.scalarCurvature_apply]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [← htr]
    exact LinearMap.BilinMap.metricTrace_nonneg hnonneg
  · rw [← g.norm_sq x v, ← htr]
    exact LinearMap.BilinMap.apply_self_le_metricTrace_mul_norm_sq hnonneg v

end Bundle.ContMDiffRiemannianMetric
