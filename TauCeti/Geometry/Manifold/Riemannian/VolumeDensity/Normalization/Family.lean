/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normalization
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# Time and metric families for volume normalization

For a smooth metric family on an open time domain `s`, the normalized clock integrates
the positive metric scale from a reference time `t₀`. The clock is smooth on `s` for any
`t₀`, even when `s` is disconnected. Its derivative at `t` equals the metric scale at `t`
when the closed segment between `t₀` and `t` lies in `s`.

Suppose now that `s` is an open interval. The chosen right inverse `volumeNormalizedTimeInv`
is smooth on the image. When `t₀ ∈ s`, the clock is strictly increasing, its image is open
and the right inverse is a two-sided inverse. For `t₀` outside `s`, the integral can be
undefined throughout `s`, in which case the clock is constant there.

Evaluating the rescaled metrics at the times selected by the right inverse gives a smooth
family on the image, with the reference volume in positive dimension.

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

/-- If the metric family is smooth on an open set containing the closed segment from
`t₀` to `t`, the derivative of the normalized clock at `t` equals the metric scale there. -/
theorem IsSmoothMetricFamilyOn.hasDerivAt_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hseg : uIcc t₀ t ⊆ s) :
    HasDerivAt (volumeNormalizedTime (I := I) (M := M) g₀ g t₀)
      (volumeNormalizationScale (I := I) (M := M) g₀ (g t)) t :=
  (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn.hasDerivAt_primitive
    (hs.mem_nhds (hseg right_mem_uIcc)) hseg

/-- For a smooth metric family on an open time domain, the normalized clock is smooth there
for any reference time. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (volumeNormalizedTime (I := I) (M := M) g₀ g t₀) s := by
  intro t ht
  obtain ⟨a, b, ht', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds ht)
  have h := ((hg.contDiffOn_volumeNormalizationScale hs g₀).mono hab).contDiffOn_primitive
    ordConnected_Ioo t₀
  exact ((h.contDiffAt (isOpen_Ioo.mem_nhds ht')).of_le (by simp)).contDiffWithinAt

/-- For a smooth metric family on an open interval containing `t₀`, the normalized clock
is strictly increasing there. -/
theorem IsSmoothMetricFamilyOn.strictMonoOn_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    StrictMonoOn (volumeNormalizedTime (I := I) (M := M) g₀ g t₀) s :=
  (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn.strictMonoOn_primitive
    hconv.ordConnected ht₀
    (fun q _ ↦ volumeNormalizationScale_pos g₀ (g q))

/-- For a smooth metric family on an open interval containing `t₀`, the normalized-time
image of that interval is open. -/
theorem IsSmoothMetricFamilyOn.isOpen_image_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    IsOpen (volumeNormalizedTime (I := I) (M := M) g₀ g t₀ '' s) :=
  (hg.strictMonoOn_volumeNormalizedTime hs hconv ht₀).injOn.isOpen_image
    (hg.contDiffOn_volumeNormalizedTime hs).continuousOn hs

/-- For a smooth metric family on an open interval, the normalized-time image is an
interval for any reference time. -/
theorem IsSmoothMetricFamilyOn.convex_image_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) :
    Convex ℝ (volumeNormalizedTime g₀ g t₀ '' s) := by
  have hw := (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn
  exact ((hw.locallyIntegrableOn hs.measurableSet).ordConnected_image_primitive
    hconv.ordConnected t₀).convex

/-- Chosen right inverse of the normalized clock on the image of `s`. For a smooth metric
family on an open interval `s` containing `t₀`, this is a two-sided inverse. -/
def _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTimeInv
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) : ℝ → ℝ :=
  Function.invFunOn (volumeNormalizedTime g₀ g t₀) s

omit [T2Space M] [Nonempty M] in
/-- The chosen right inverse is defined using `Function.invFunOn` on the time domain `s`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTimeInv_def
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) :
    g₀.volumeNormalizedTimeInv g t₀ s = Function.invFunOn (g₀.volumeNormalizedTime g t₀) s :=
  (rfl)

omit [T2Space M] [Nonempty M] in
/-- The chosen right inverse maps the normalized-time image into the original time domain. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTimeInv_mem
    (g₀ : Metric) {g : ℝ → Metric} {s : Set ℝ} {t₀ τ : ℝ}
    (hτ : τ ∈ volumeNormalizedTime g₀ g t₀ '' s) :
    volumeNormalizedTimeInv g₀ g t₀ s τ ∈ s := by
  rcases hτ with ⟨q, hq, rfl⟩
  exact Function.invFunOn_apply_mem hq

omit [T2Space M] [Nonempty M] in
/-- Applying the clock to the chosen preimage recovers the normalized time. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedTime_volumeNormalizedTimeInv
    (g₀ : Metric) {g : ℝ → Metric} {s : Set ℝ} {t₀ τ : ℝ}
    (hτ : τ ∈ volumeNormalizedTime g₀ g t₀ '' s) :
    volumeNormalizedTime g₀ g t₀ (volumeNormalizedTimeInv g₀ g t₀ s τ) = τ :=
  Function.invFunOn_eq hτ

/-- For a smooth metric family on an open interval containing `t₀`, applying the right
inverse to the normalized time recovers the original time. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedTimeInv_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    volumeNormalizedTimeInv g₀ g t₀ s (volumeNormalizedTime g₀ g t₀ t) = t :=
  (hg.strictMonoOn_volumeNormalizedTime hs hconv ht₀).injOn.leftInvOn_invFunOn ht

/-- For a smooth metric family on an open interval containing `t₀`, the inverse clock
returns `t₀` at normalized time zero. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedTimeInv_zero
    {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s)
    (g₀ : Metric) :
    g₀.volumeNormalizedTimeInv g t₀ s 0 = t₀ := by
  simpa only [volumeNormalizedTime_self] using
    hg.volumeNormalizedTimeInv_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ ht₀

/-- For a smooth metric family on an open interval containing `t₀`, the derivative of the
inverse clock at the image of `t` is the reciprocal of the metric scale at `t`. -/
theorem IsSmoothMetricFamilyOn.hasDerivAt_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    HasDerivAt (volumeNormalizedTimeInv g₀ g t₀ s)
      (volumeNormalizationScale g₀ (g t))⁻¹ (volumeNormalizedTime g₀ g t₀ t) :=
  (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn.hasDerivAt_invFunOn_primitive
    (hg.strictMonoOn_volumeNormalizedTime hs hconv ht₀).injOn
    subset_rfl (hs.mem_nhds ht) (volumeNormalizationScale_pos g₀ (g t)).ne'

/-- For a smooth metric family on an open interval, the chosen right inverse of the clock
is smooth on the normalized-time image for any reference time. If the reference time belongs
to the interval, this is a two-sided inverse. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) :
    ContDiffOn ℝ ∞ (volumeNormalizedTimeInv g₀ g t₀ s) (volumeNormalizedTime g₀ g t₀ '' s) := by
  exact ((hg.contDiffOn_volumeNormalizationScale hs g₀).contDiffOn_invFunOn_primitive
    hconv.ordConnected t₀
    (fun q _ ↦ (volumeNormalizationScale_pos g₀ (g q)).ne')).of_le (by simp)

end TimeChange

/-- The rescaled metric family composed with the chosen right inverse of the clock. -/
def _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedFamily
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) : ℝ → Metric :=
  fun τ ↦ volumeNormalizedMetric g₀ (g (volumeNormalizedTimeInv g₀ g t₀ s τ))

omit [T2Space M] [Nonempty M] in
/-- At any time, the normalized family evaluates the rescaled metric at the selected time. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.volumeNormalizedFamily_def
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) (τ : ℝ) :
    volumeNormalizedFamily g₀ g t₀ s τ =
      g₀.volumeNormalizedMetric (g (volumeNormalizedTimeInv g₀ g t₀ s τ)) :=
  (rfl)

section NormalizedFamily

/-- For a smooth metric family on an open interval containing `t₀`, the normalized family
at the new time is the rescaled metric at the original time. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedFamily_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    volumeNormalizedFamily g₀ g t₀ s (volumeNormalizedTime g₀ g t₀ t) =
      volumeNormalizedMetric g₀ (g t) := by
  rw [volumeNormalizedFamily_def, hg.volumeNormalizedTimeInv_volumeNormalizedTime hs hconv ht₀ ht]

/-- For a smooth metric family on an open interval, the normalized family is jointly smooth
on the normalized-time image for any reference time. -/
theorem IsSmoothMetricFamilyOn.isSmoothMetricFamilyOn_volumeNormalizedFamily
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) :
    IsSmoothMetricFamilyOn (volumeNormalizedFamily g₀ g t₀ s)
      (volumeNormalizedTime g₀ g t₀ '' s) := by
  have hscaled : IsSmoothMetricFamilyOn (fun q ↦ g₀.volumeNormalizedMetric (g q)) s := by
    simpa only [volumeNormalizedMetric_def] using
      hg.rescale_const (hg.contDiffOn_volumeNormalizationScale hs g₀)
        (fun q ↦ volumeNormalizationScale_pos g₀ (g q))
  exact hscaled.comp (hg.contDiffOn_volumeNormalizedTimeInv (g₀ := g₀) (t₀ := t₀) hs hconv)
    fun _ hτ ↦ g₀.volumeNormalizedTimeInv_mem hτ

/-- For a smooth metric family on an open interval containing `t₀`, the normalized family
at time zero is the normalized metric at `t₀`. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedFamily_zero
    {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s)
    (g₀ : Metric) :
    g₀.volumeNormalizedFamily g t₀ s 0 = g₀.volumeNormalizedMetric (g t₀) := by
  rw [volumeNormalizedFamily_def, hg.volumeNormalizedTimeInv_zero hs hconv ht₀ g₀]

/-- For a smooth metric family on an open interval containing `t₀`, choosing `g t₀` as
reference fixes the initial slice. -/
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
