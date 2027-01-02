/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normalization.Family
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.RicciFlow.Volume.FixedSet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Volume normalization of Ricci flow

On a nonempty compact manifold of positive dimension, scale each metric by
`(V₀ / V(t)) ^ (2 / n)` to fix its volume. The mean scalar curvature determines
the logarithmic derivative of this factor along a Ricci flow. The derivative of the inverse
scale is minus twice the normalized mean scalar curvature divided by dimension. The normalized
clock `volumeNormalizedTime` integrates the scale from a reference time in the
original open time interval. With this choice, `volumeNormalizedTimeInv` is a smooth
two-sided inverse on the image. Composing the rescaled metrics with this inverse gives
`volumeNormalizedFamily`.

`IsRicciFlowOn.isVolumeNormalizedRicciFlowOn_volumeNormalizedFamily` proves
`IsVolumeNormalizedRicciFlowOn` for the new family, with metric velocity
`-2 Ric + (2 / n) avg g`, where `avg` is its mean scalar curvature.
In positive dimension the normalized family has the reference volume at every time.

## References

* P. Topping, *Lectures on the Ricci Flow*, §1.2.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

open ContMDiffRiemannianMetric TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

local notation "Metric" =>
  ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)
local notation "Vol" g:arg => riemannianTotalVolume I (WithMetric g)
local notation "dim" => (Module.finrank ℝ E : ℝ)

variable [Nonempty M]

namespace TauCeti

/-- Along a Ricci flow the scale derivative is the scale times twice the mean scalar curvature
divided by the dimension. -/
theorem IsRicciFlowOn.hasDerivAt_volumeNormalizationScale {g : ℝ → Metric} {s : Set ℝ}
    (hflow : IsRicciFlowOn g s) (g₀ : Metric) {t : ℝ} (ht : t ∈ interior s) :
    HasDerivAt (fun q ↦ volumeNormalizationScale g₀ (g q))
      ((2 / dim) * averageScalarCurvature (g t) * volumeNormalizationScale g₀ (g t)) t := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hg : 0 < Vol (g t) := riemannianTotalVolume_pos
  have hlog := (hflow.hasDerivAt_riemannianTotalVolume ht).log hg.ne'
  have hmean : HasDerivAt (fun q ↦ Real.log (Vol (g q)))
      (-averageScalarCurvature (g t)) t := by
    simpa only [ContMDiffRiemannianMetric.averageScalarCurvature_def, neg_div] using hlog
  have h := ((hmean.const_sub (Real.log (Vol g₀))).const_mul (2 / dim)).exp
  convert h using 1 <;> simp only [volumeNormalizationScale_def]
  ring

/-- In original time the inverse scale differentiates to minus twice the normalized
mean scalar curvature divided by dimension. -/
theorem IsRicciFlowOn.hasDerivAt_inv_volumeNormalizationScale
    {g : ℝ → Metric} {s : Set ℝ}
    (hg : IsRicciFlowOn g s) (g₀ : Metric) {t : ℝ} (ht : t ∈ interior s) :
    HasDerivAt (fun q ↦ (g₀.volumeNormalizationScale (g q))⁻¹)
      (-(2 / dim) * (g₀.volumeNormalizedMetric (g t)).averageScalarCurvature) t := by
  have hpos := g₀.volumeNormalizationScale_pos (g t)
  rw [averageScalarCurvature_volumeNormalizedMetric]
  convert (hg.hasDerivAt_volumeNormalizationScale g₀ ht).inv hpos.ne' using 1
  field_simp

/-- A smooth volume-normalized Ricci flow satisfies the Ricci equation with the mean scalar
curvature correction. -/
structure IsVolumeNormalizedRicciFlowOn (g : ℝ → Metric) (s : Set ℝ) : Prop where
  /-- The metric coefficients are jointly smooth on the time domain. -/
  isSmoothMetricFamilyOn : IsSmoothMetricFamilyOn g s
  /-- The metric velocity equals minus twice Ricci plus the spatially constant scale term. -/
  hasDerivWithinAt (t : ℝ) (ht : t ∈ s) (x : M) (u v : TangentSpace I x) :
    HasDerivWithinAt (fun q ↦ (g q).inner x u v)
      (-2 * (g t).ricciTensor x u v +
        (2 / dim) * averageScalarCurvature (g t) * (g t).inner x u v) s t

omit [Nonempty M] in
/-- Restricting the time set preserves the normalized Ricci-flow equation. -/
theorem IsVolumeNormalizedRicciFlowOn.mono {g : ℝ → Metric} {s u : Set ℝ}
    (h : IsVolumeNormalizedRicciFlowOn g s) (hu : u ⊆ s) : IsVolumeNormalizedRicciFlowOn g u :=
  ⟨h.isSmoothMetricFamilyOn.mono hu,
    fun t ht x v w ↦ (h.hasDerivWithinAt t (hu ht) x v w).mono hu⟩

omit [Nonempty M] in
/-- A family agreeing with a normalized Ricci flow on its time domain is a normalized flow there. -/
theorem IsVolumeNormalizedRicciFlowOn.congr {g g' : ℝ → Metric} {s : Set ℝ}
    (h : IsVolumeNormalizedRicciFlowOn g s) (heq : EqOn g' g s) :
    IsVolumeNormalizedRicciFlowOn g' s := by
  refine ⟨h.isSmoothMetricFamilyOn.congr heq, ?_⟩
  intro t ht x u v
  rw [heq ht]
  exact (h.hasDerivWithinAt t ht x u v).congr_of_mem (fun q hq ↦ by rw [heq hq]) ht

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

omit [Nonempty M] in
/-- A constant Einstein metric is a stationary volume-normalized Ricci flow. -/
theorem isVolumeNormalizedRicciFlowOn_const_of_ricciTensor_eq_mul_inner (g : Metric)
    {c : ℝ} (hRic : ∀ x u v, g.ricciTensor x u v = c * g.inner x u v) (s : Set ℝ) :
    IsVolumeNormalizedRicciFlowOn (fun _ ↦ g) s := by
  refine ⟨isSmoothMetricFamilyOn_const g s, fun t _ x u v ↦ ?_⟩
  let : Nonempty M := ⟨x⟩
  have hmean := g.averageScalarCurvature_eq_of_ricciTensor_eq_mul_inner hRic
  have hcancel : -2 * g.ricciTensor x u v +
      (2 / dim) * g.averageScalarCurvature * g.inner x u v = 0 := by
    rw [hRic, hmean]
    by_cases hdim : Module.finrank ℝ E = 0
    · have : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.mp (by rwa [TauCeti.finrank_tangentSpace])
      rw [Subsingleton.elim u 0]
      simp
    · have hd : dim ≠ 0 := by exact_mod_cast hdim
      field_simp
      ring
  simpa only [hcancel] using (hasDerivAt_const t (g.inner x u v)).hasDerivWithinAt

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

/-- For a compact Ricci flow on an open interval containing the reference time, rescaling
the metrics and using the normalized clock gives the volume-normalized Ricci equation on
the image of the interval. -/
theorem IsRicciFlowOn.isVolumeNormalizedRicciFlowOn_volumeNormalizedFamily
    {g : ℝ → Metric} {s : Set ℝ} (hflow : IsRicciFlowOn g s)
    (hs : IsOpen s) (hconv : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (g₀ : Metric) :
    IsVolumeNormalizedRicciFlowOn (volumeNormalizedFamily g₀ g t₀ s)
      (volumeNormalizedTime g₀ g t₀ '' s) := by
  have hg := hflow.isSmoothMetricFamilyOn
  refine ⟨hg.isSmoothMetricFamilyOn_volumeNormalizedFamily hs hconv, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ x u v
  let τ := volumeNormalizedTime g₀ g t₀ t
  have hint : t ∈ interior s := by simpa only [hs.interior_eq] using ht
  have heq := hg.volumeNormalizedTimeInv_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ ht
  have hinv := hg.hasDerivAt_volumeNormalizedTimeInv (g₀ := g₀) hs hconv ht₀ ht
  have hscale := hflow.hasDerivAt_volumeNormalizationScale g₀ hint
  have hmetric := (hflow.isRicciFlowAt hint).hasDerivAt x u v
  have hdiff := (hscale.mul hmetric).comp_of_eq τ hinv heq.symm
  rw [hg.volumeNormalizedFamily_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ ht,
    g₀.ricciTensor_volumeNormalizedMetric, g₀.averageScalarCurvature_volumeNormalizedMetric]
  apply HasDerivAt.hasDerivWithinAt
  have hnonzero : volumeNormalizationScale g₀ (g t) ≠ 0 :=
    (volumeNormalizationScale_pos g₀ (g t)).ne'
  convert hdiff using 1
  · ext q
    simp only [volumeNormalizedFamily_def, volumeNormalizedMetric_inner, Function.comp_apply,
      Pi.mul_apply]
  · simp only [volumeNormalizedMetric_inner]
    field_simp
    ring

end TauCeti
