/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Scaling

/-!
# Average scalar curvature

The average scalar curvature is the scalar curvature integral divided by total volume.
It scales inversely with a positive constant rescaling of the metric.

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

local notation "Metric" =>
  ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)
local notation "Vol" g:arg => riemannianTotalVolume I (WithMetric g)

/-- The mean scalar curvature of a compact manifold for a given metric. -/
def averageScalarCurvature (g : Metric) : ℝ :=
  (∫ x : WithMetric g, g.scalarCurvature x.ofWithMetric
    ∂riemannianVolume I (WithMetric g)) / Vol g

/-- The mean scalar curvature is its integral divided by total volume. -/
theorem averageScalarCurvature_def (g : Metric) :
    g.averageScalarCurvature =
      (∫ x : WithMetric g, g.scalarCurvature x.ofWithMetric
        ∂riemannianVolume I (WithMetric g)) / Vol g :=
  (rfl)

variable [Nonempty M]

/-- On a nonempty compact manifold, the total scalar curvature is the average scalar curvature
times the volume. -/
theorem integral_scalarCurvature_eq_averageScalarCurvature_mul (g : Metric) :
    ∫ x : WithMetric g, g.scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric g) =
      g.averageScalarCurvature * Vol g := by
  rw [averageScalarCurvature_def, div_mul_cancel₀ _ riemannianTotalVolume_pos.ne']

/-- If the scalar curvature is constant, its mean is that constant. -/
theorem averageScalarCurvature_eq_const (g : Metric) {c : ℝ}
    (h : ∀ x, g.scalarCurvature x = c) : g.averageScalarCurvature = c := by
  simp only [averageScalarCurvature_def, h, integral_const_riemannianVolume,
    mul_div_cancel_right₀ _ riemannianTotalVolume_pos.ne']

/-- The mean scalar curvature of an Einstein metric is its Einstein coefficient times
the dimension. -/
theorem averageScalarCurvature_eq_of_ricciTensor_eq_mul_inner (g : Metric) {c : ℝ}
    (hRic : ∀ x u v, g.ricciTensor x u v = c * g.inner x u v) :
    g.averageScalarCurvature = (Module.finrank ℝ E : ℝ) * c := by
  refine g.averageScalarCurvature_eq_const fun x ↦ ?_
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [g.scalarCurvature_def,
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_of_ricciTensor_eq_smul_inner
      x c, TauCeti.finrank_tangentSpace]
  ext u v
  simpa only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, g.inner_eq,
    g.ricciTensor_def] using hRic x u v

omit [Nonempty M] in
/-- A constant metric rescaling multiplies the mean scalar curvature by the reciprocal
of the positive scale. -/
@[simp] theorem averageScalarCurvature_rescale_const (g : Metric) {c : ℝ} (hc : 0 < c) :
    (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).averageScalarCurvature =
      c⁻¹ * g.averageScalarCurvature := by
  simp only [averageScalarCurvature_def]
  rw [WithMetric.integral_riemannianVolume_rescale
      (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).scalarCurvature]
  simp only [WithMetric.riemannianTotalVolume_rescale, integral_const_riemannianVolume,
    scalarCurvature_rescale_const, smul_eq_mul, integral_const_mul]
  have hscale := (Real.rpow_pos_of_pos hc ((Module.finrank ℝ E : ℝ) / 2)).ne'
  by_cases hv : Vol g = 0
  · simp only [hv, mul_zero, div_zero]
  · field_simp [hscale, hc.ne', hv]

end Bundle.ContMDiffRiemannianMetric
