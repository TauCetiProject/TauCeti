/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normalization
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Time and metric families for volume normalization

The normalized clock integrates the metric scale on a time interval. Its inverse
is smooth on the image of the interval. Evaluating the normalized metric family at
the inverse clock provides a smooth family with the reference volume in positive dimension.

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

variable [Nonempty M]

namespace TauCeti

/-- The normalized time elapsed from `t₀` is the integral of the positive metric scale. -/
def _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTime
    (g₀ : Metric) (g : ℝ → Metric) (t₀ t : ℝ) : ℝ :=
  ∫ q in t₀..t, volumeNormalizationScale g₀ (g q)

omit [T2Space M] [Nonempty M] in
/-- The normalized clock is the interval integral of the metric scale. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTime_def
    (g₀ : Metric) (g : ℝ → Metric) (t₀ t : ℝ) :
    g₀.volumeNormalizedTime g t₀ t = ∫ q in t₀..t, g₀.volumeNormalizationScale (g q) :=
  (rfl)

omit [T2Space M] [Nonempty M] in
/-- The normalized time at the reference time is zero. -/
@[simp]
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTime_self
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) :
    volumeNormalizedTime g₀ g t₀ t₀ = 0 :=
  intervalIntegral.integral_same

section TimeChange

/-- The normalized time runs at the rate prescribed by the metric scale. -/
theorem IsSmoothMetricFamilyOn.hasDerivAt_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    HasDerivAt (volumeNormalizedTime (I := I) (M := M) g₀ g t₀)
      (volumeNormalizationScale (I := I) (M := M) g₀ (g t)) t :=
  intervalIntegral.hasDerivAt_primitive (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn
    (hs.mem_nhds ht) (hconv.ordConnected.uIcc_subset ht₀ ht)

/-- The normalized time is smooth on the original time interval. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    ContDiffOn ℝ ∞ (volumeNormalizedTime (I := I) (M := M) g₀ g t₀) s := by
  exact (intervalIntegral.contDiffOn_primitive (hg.contDiffOn_volumeNormalizationScale hs g₀)
    hs hconv.ordConnected ht₀).of_le (by simp)

/-- The normalized time is strictly increasing on the original time interval. -/
theorem IsSmoothMetricFamilyOn.strictMonoOn_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    StrictMonoOn (volumeNormalizedTime (I := I) (M := M) g₀ g t₀) s :=
  intervalIntegral.strictMonoOn_primitive
    (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn hs hconv.ordConnected ht₀
    (fun q _ ↦ volumeNormalizationScale_pos g₀ (g q))

/-- The normalized-time image of an open time interval is open. -/
theorem IsSmoothMetricFamilyOn.isOpen_image_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    IsOpen (volumeNormalizedTime (I := I) (M := M) g₀ g t₀ '' s) :=
  intervalIntegral.isOpen_image_primitive
    (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn hs hconv.ordConnected ht₀
    (fun q _ ↦ volumeNormalizationScale_pos g₀ (g q))

/-- The normalized-time image of an open time interval is an interval. -/
theorem IsSmoothMetricFamilyOn.convex_image_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    Convex ℝ (volumeNormalizedTime g₀ g t₀ '' s) :=
  (intervalIntegral.ordConnected_image_primitive
    (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn hs hconv.ordConnected ht₀).convex

/-- Inverse of the normalized time on the image of the original time interval. -/
def _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTimeInv
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) : ℝ → ℝ :=
  Function.invFunOn (volumeNormalizedTime g₀ g t₀) s

omit [T2Space M] [Nonempty M] in
/-- The inverse normalization clock is the inverse function on the original time interval. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTimeInv_def
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) :
    g₀.volumeNormalizedTimeInv g t₀ s = Function.invFunOn (g₀.volumeNormalizedTime g t₀) s :=
  (rfl)

omit [T2Space M] [Nonempty M] in
/-- The inverse clock maps the normalized-time image into the original time domain. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTimeInv_mem
    (g₀ : Metric) {g : ℝ → Metric} {s : Set ℝ} {t₀ τ : ℝ}
    (hτ : τ ∈ volumeNormalizedTime g₀ g t₀ '' s) :
    volumeNormalizedTimeInv g₀ g t₀ s τ ∈ s := by
  rcases hτ with ⟨q, hq, rfl⟩
  exact Function.invFunOn_apply_mem hq

omit [T2Space M] [Nonempty M] in
/-- Applying the time change to the inverse time on its image recovers the normalized time. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTime_volumeNormalizedTimeInv
    (g₀ : Metric) {g : ℝ → Metric} {s : Set ℝ} {t₀ τ : ℝ}
    (hτ : τ ∈ volumeNormalizedTime g₀ g t₀ '' s) :
    volumeNormalizedTime g₀ g t₀ (volumeNormalizedTimeInv g₀ g t₀ s τ) = τ :=
  Function.invFunOn_eq hτ

/-- Applying the inverse time change to the normalized time recovers the original time. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedTimeInv_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    volumeNormalizedTimeInv g₀ g t₀ s (volumeNormalizedTime g₀ g t₀ t) = t :=
  intervalIntegral.leftInvOn_invFunOn_primitive
    (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn hs hconv.ordConnected ht₀
    (fun q _ ↦ volumeNormalizationScale_pos g₀ (g q)) ht

/-- At normalized time zero, the inverse clock returns the starting time. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedTimeInv_zero
    {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s)
    (g₀ : Metric) :
    g₀.volumeNormalizedTimeInv g t₀ s 0 = t₀ := by
  simpa only [volumeNormalizedTime_self] using
    hg.volumeNormalizedTimeInv_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ ht₀

/-- The inverse clock has derivative equal to the reciprocal of the metric scale. -/
theorem IsSmoothMetricFamilyOn.hasDerivAt_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    HasDerivAt (volumeNormalizedTimeInv g₀ g t₀ s)
      (volumeNormalizationScale g₀ (g t))⁻¹ (volumeNormalizedTime g₀ g t₀ t) :=
  intervalIntegral.hasDerivAt_invFunOn_primitive
    (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn hs hconv.ordConnected ht₀ ht
    (fun q _ ↦ volumeNormalizationScale_pos g₀ (g q))

/-- The inverse time change is smooth on the normalized-time image. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    ContDiffOn ℝ ∞ (volumeNormalizedTimeInv g₀ g t₀ s) (volumeNormalizedTime g₀ g t₀ '' s) := by
  exact (intervalIntegral.contDiffOn_invFunOn_primitive
    (hg.contDiffOn_volumeNormalizationScale hs g₀) hs hconv.ordConnected ht₀
    (fun q _ ↦ volumeNormalizationScale_pos g₀ (g q))).of_le (by simp)

end TimeChange

/-- The normalized metric family is the rescaled family evaluated at the inverse time. -/
def _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedFamily
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) : ℝ → Metric :=
  fun τ ↦ volumeNormalizedMetric g₀ (g (volumeNormalizedTimeInv g₀ g t₀ s τ))

omit [T2Space M] [Nonempty M] in
/-- At any time, the normalized family is the normalized metric at the inverse-clock time. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedFamily_def
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) (τ : ℝ) :
    volumeNormalizedFamily g₀ g t₀ s τ =
      g₀.volumeNormalizedMetric (g (volumeNormalizedTimeInv g₀ g t₀ s τ)) :=
  (rfl)

section NormalizedFamily

/-- The normalized family at the new time is the rescaled metric at the original time. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedFamily_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    volumeNormalizedFamily g₀ g t₀ s (volumeNormalizedTime g₀ g t₀ t) =
      volumeNormalizedMetric g₀ (g t) := by
  rw [volumeNormalizedFamily_def, hg.volumeNormalizedTimeInv_volumeNormalizedTime hs hconv ht₀ ht]

/-- The normalized family is jointly smooth on the image of the original time interval. -/
theorem IsSmoothMetricFamilyOn.isSmoothMetricFamilyOn_volumeNormalizedFamily
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    IsSmoothMetricFamilyOn (volumeNormalizedFamily g₀ g t₀ s)
      (volumeNormalizedTime g₀ g t₀ '' s) := by
  have hscaled : IsSmoothMetricFamilyOn (fun q ↦ g₀.volumeNormalizedMetric (g q)) s := by
    simpa only [volumeNormalizedMetric_def] using
      hg.rescale_const (hg.contDiffOn_volumeNormalizationScale hs g₀)
        (fun q ↦ volumeNormalizationScale_pos g₀ (g q))
  exact hscaled.comp (hg.contDiffOn_volumeNormalizedTimeInv (g₀ := g₀) hs hconv ht₀)
    fun _ hτ ↦ g₀.volumeNormalizedTimeInv_mem hτ

/-- At normalized time zero, the family is the normalized starting metric. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedFamily_zero
    {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s)
    (g₀ : Metric) :
    g₀.volumeNormalizedFamily g t₀ s 0 = g₀.volumeNormalizedMetric (g t₀) := by
  rw [volumeNormalizedFamily_def, hg.volumeNormalizedTimeInv_zero hs hconv ht₀ g₀]

/-- Choosing the initial metric as reference fixes the initial slice. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedFamily_self_zero
    {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    volumeNormalizedFamily (g t₀) g t₀ s 0 = g t₀ := by
  simpa only [volumeNormalizedMetric_self] using hg.volumeNormalizedFamily_zero hs hconv ht₀ (g t₀)

end NormalizedFamily

omit [T2Space M] [Nonempty M] in
/-- Every slice of the normalized family has the reference volume in positive dimension. -/
@[simp]
theorem _root_.Bundle.ContMDiffRiemannianMetric.riemannianTotalVolume_volumeNormalizedFamily
    (g₀ : Metric) (g : ℝ → Metric) (hdim : 0 < Module.finrank ℝ E) (t₀ : ℝ) (s : Set ℝ) (τ : ℝ) :
    Vol (volumeNormalizedFamily g₀ g t₀ s τ) = Vol g₀ :=
  g₀.riemannianTotalVolume_volumeNormalizedMetric (g (volumeNormalizedTimeInv g₀ g t₀ s τ)) hdim

end TauCeti
