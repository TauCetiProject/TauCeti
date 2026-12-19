/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

/-!
# The average scalar curvature of a metric on a compact manifold

The average scalar curvature of a smooth metric `g` on a compact manifold is

`ρ(g) = Vol(g)⁻¹ ∫ Scal(g) dμ_g`,

the total scalar curvature divided by the volume, with both taken on the metric-indexed copy
`TauCeti.WithMetric g` of the manifold. It is the coefficient of the radial term of the
volume-normalized Ricci flow `∂_τ g = -2 Ric(g) + (2 / n) ρ(g) g`. Since `Scal(c g) = c⁻¹ Scal(g)`
and the volume measure of `c g` is `c ^ (n / 2)` times that of `g`, the average scalar curvature
scales as `ρ(c g) = c⁻¹ ρ(g)` for a constant `c > 0`. On a nonempty manifold, a metric of constant
scalar curvature `k` has `ρ = k`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.averageScalarCurvature`: the average scalar curvature.
* `Bundle.ContMDiffRiemannianMetric.averageScalarCurvature_rescale_const`: `ρ(c g) = c⁻¹ ρ(g)`.
* `Bundle.ContMDiffRiemannianMetric.averageScalarCurvature_eq_of_forall_scalarCurvature_eq`:
  on a nonempty manifold, constant scalar curvature `k` gives `ρ = k`.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306.
-/

public noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The average scalar curvature `ρ(g) = Vol(g)⁻¹ ∫ Scal(g) dμ_g` of a metric on a compact
manifold. -/
def averageScalarCurvature : ℝ :=
  (∫ x : WithMetric g, g.scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric g)) /
    riemannianTotalVolume I (WithMetric g)

/-- The average scalar curvature is the total scalar curvature divided by the volume. -/
theorem averageScalarCurvature_def :
    g.averageScalarCurvature =
      (∫ x : WithMetric g, g.scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric g)) /
        riemannianTotalVolume I (WithMetric g) :=
  (rfl)

/-- On a nonempty compact manifold, the total scalar curvature is the average scalar curvature
times the volume. -/
theorem integral_scalarCurvature_eq_averageScalarCurvature_mul [Nonempty M] :
    ∫ x : WithMetric g, g.scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric g) =
      g.averageScalarCurvature * riemannianTotalVolume I (WithMetric g) := by
  rw [averageScalarCurvature_def, div_mul_cancel₀ _ riemannianTotalVolume_pos.ne']

/-- A metric of constant scalar curvature `k` on a nonempty compact manifold has average scalar
curvature `k`. -/
theorem averageScalarCurvature_eq_of_forall_scalarCurvature_eq [Nonempty M] {k : ℝ}
    (h : ∀ x, g.scalarCurvature x = k) : g.averageScalarCurvature = k := by
  simp only [averageScalarCurvature_def, h, integral_const_riemannianVolume]
  exact mul_div_cancel_right₀ k riemannianTotalVolume_pos.ne'

/-- **Scaling of the average scalar curvature.** Multiplying a metric by a positive constant `c`
multiplies its average scalar curvature by `c⁻¹`. -/
@[simp]
theorem averageScalarCurvature_rescale_const {c : ℝ} (hc : 0 < c) :
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).averageScalarCurvature =
      c⁻¹ * g.averageScalarCurvature := by
  rw [averageScalarCurvature_def, averageScalarCurvature_def,
    riemannianTotalVolume_rescale_const (g := g) hc,
    integral_riemannianVolume_rescale (g.rescale (fun _ ↦ c) contMDiff_const _).scalarCurvature]
  simp only [scalarCurvature_rescale_const, smul_eq_mul, integral_const_mul]
  rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc _).ne', mul_div_assoc]

end Bundle.ContMDiffRiemannianMetric
