/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.ScalarAverage
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Family
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Volume normalization of Riemannian metrics

A reference metric determines a positive rescaling of any metric on the same compact
manifold. In positive dimension the rescaled metric has the reference volume.

## References

* P. Topping, *Lectures on the Ricci Flow*, §1.2.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

local notation "Metric" =>
  ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)
local notation "Vol" g:arg => riemannianTotalVolume I (WithMetric g)
local notation "dim" => (Module.finrank ℝ E : ℝ)

/-- The metric scale whose effect on total volume is to replace the current volume by the
reference metric's volume in positive dimension. -/
def volumeNormalizationScale (g₀ g : Metric) : ℝ :=
  Real.exp ((2 / dim) * (Real.log (Vol g₀) - Real.log (Vol g)))

omit [T2Space M] in
/-- The normalization scale is the exponential of twice the log volume ratio over the dimension. -/
theorem volumeNormalizationScale_def (g₀ g : Metric) :
    g₀.volumeNormalizationScale g =
      Real.exp ((2 / dim) * (Real.log (Vol g₀) - Real.log (Vol g))) :=
  (rfl)

omit [T2Space M] in
/-- The volume normalization scale is positive. -/
theorem volumeNormalizationScale_pos (g₀ g : Metric) :
    0 < g₀.volumeNormalizationScale g :=
  Real.exp_pos _

omit [T2Space M] in
/-- A metric has unit volume scale relative to itself. -/
@[simp] theorem volumeNormalizationScale_self
    (g : Metric) : g.volumeNormalizationScale g = 1 := by
  simp [volumeNormalizationScale]

variable [Nonempty M]

omit [T2Space M] in
/-- The metric scale is the volume ratio raised to the power two over the dimension. -/
theorem volumeNormalizationScale_eq_rpow (g₀ g : Metric) :
    g₀.volumeNormalizationScale g = (Vol g₀ / Vol g) ^ (2 / dim) := by
  have hg₀ : 0 < Vol g₀ := riemannianTotalVolume_pos
  have hg : 0 < Vol g := riemannianTotalVolume_pos
  rw [volumeNormalizationScale, Real.rpow_def_of_pos (div_pos hg₀ hg),
    Real.log_div hg₀.ne' hg.ne', mul_comm]

/-- Rescale the metric by the volume normalization scale. In positive dimension the result
has the reference metric's total volume. -/
def volumeNormalizedMetric (g₀ g : Metric) : Metric :=
  g.rescale (fun _ ↦ volumeNormalizationScale g₀ g) contMDiff_const
    (fun _ ↦ volumeNormalizationScale_pos g₀ g)

omit [T2Space M] [Nonempty M] in
/-- The normalized metric is a constant rescaling by the normalization scale. -/
theorem volumeNormalizedMetric_def (g₀ g : Metric) :
    g₀.volumeNormalizedMetric g =
      g.rescale (fun _ ↦ volumeNormalizationScale g₀ g) contMDiff_const
        (fun _ ↦ volumeNormalizationScale_pos g₀ g) := (rfl)

omit [T2Space M] [Nonempty M] in
/-- The normalized inner product is the original one multiplied by the positive scale. -/
@[simp] theorem volumeNormalizedMetric_inner
    (g₀ g : Metric) (x : M) (u v : TangentSpace I x) :
    (g₀.volumeNormalizedMetric g).inner x u v = g₀.volumeNormalizationScale g * g.inner x u v :=
  g.rescale_inner (fun _ ↦ g₀.volumeNormalizationScale g) contMDiff_const
    (fun _ ↦ g₀.volumeNormalizationScale_pos g) x u v

omit [T2Space M] [Nonempty M] in
/-- Normalizing a metric to its own volume leaves it unchanged. -/
@[simp]
theorem volumeNormalizedMetric_self (g : Metric) :
    g.volumeNormalizedMetric g = g := by
  apply ContMDiffRiemannianMetric.ext
  intro x u v
  simp only [volumeNormalizedMetric_inner, volumeNormalizationScale_self, one_mul]

omit [Nonempty M] in
/-- Normalization preserves the covariant Ricci tensor. -/
@[simp] theorem ricciTensor_volumeNormalizedMetric
    (g₀ g : Metric) (x : M) (u v : TangentSpace I x) :
    (g₀.volumeNormalizedMetric g).ricciTensor x u v = g.ricciTensor x u v := by
  simp only [volumeNormalizedMetric, ricciTensor_def,
    ricciTensor_leviCivitaConnection_rescale_const]

omit [Nonempty M] in
/-- Normalization divides pointwise scalar curvature by the metric scale. -/
@[simp] theorem scalarCurvature_volumeNormalizedMetric (g₀ g : Metric) (x : M) :
    (g₀.volumeNormalizedMetric g).scalarCurvature x =
      (g₀.volumeNormalizationScale g)⁻¹ * g.scalarCurvature x :=
  g.scalarCurvature_rescale_const (g₀.volumeNormalizationScale_pos g) x

omit [Nonempty M] in
/-- Normalization divides the mean scalar curvature by the metric scale. -/
@[simp] theorem averageScalarCurvature_volumeNormalizedMetric
    (g₀ g : Metric) :
    (g₀.volumeNormalizedMetric g).averageScalarCurvature =
      (g₀.volumeNormalizationScale g)⁻¹ * g.averageScalarCurvature :=
  g.averageScalarCurvature_rescale_const (g₀.volumeNormalizationScale_pos g)

omit [T2Space M] [Nonempty M] in
/-- A normalized metric has the reference volume in positive dimension. -/
@[simp] theorem riemannianTotalVolume_volumeNormalizedMetric
    (g₀ g : Metric) (hdim : 0 < Module.finrank ℝ E) :
    Vol (g₀.volumeNormalizedMetric g) = Vol g₀ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hempty (k : Metric) : Vol k = 0 := by
      let : IsEmpty (WithMetric k) := ⟨fun x ↦ isEmptyElim x.ofWithMetric⟩
      exact riemannianTotalVolume_of_isEmpty
    rw [hempty, hempty]
  have hn : dim ≠ 0 := by exact_mod_cast hdim.ne'
  have hg₀ : 0 < Vol g₀ := riemannianTotalVolume_pos
  have hg : 0 < Vol g := riemannianTotalVolume_pos
  simp only [volumeNormalizedMetric, WithMetric.riemannianTotalVolume_rescale,
    integral_const_riemannianVolume, volumeNormalizationScale_eq_rpow]
  rw [← Real.rpow_mul (div_pos hg₀ hg).le]
  have hexponent : (2 / dim) * (dim / 2) = 1 := by field_simp
  rw [hexponent, Real.rpow_one, div_mul_cancel₀ _ hg.ne']

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M]

local notation "Metric" =>
  ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)
local notation "Vol" g:arg => riemannianTotalVolume I (WithMetric g)

/-- The normalization scale of a smooth metric family is smooth on an open time domain. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizationScale {g : ℝ → Metric} {s : Set ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (g₀ : Metric) :
    ContDiffOn ℝ ∞ (fun t ↦ volumeNormalizationScale g₀ (g t)) s := by
  have hvol : ContDiffOn ℝ ∞ (fun t ↦ Vol (g t)) s := fun _ ht ↦
    (hg.contDiffAt_riemannianTotalVolume (hs.mem_nhds ht)).contDiffWithinAt
  have hlog := hvol.log fun t _ ↦ (riemannianTotalVolume_pos (M := WithMetric (g t))).ne'
  simp only [volumeNormalizationScale_def]
  exact (contDiffOn_const.mul (contDiffOn_const.sub hlog)).exp

end TauCeti
