/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Family
import TauCeti.Geometry.RicciFlow.Volume.FixedSet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volume normalization of Ricci flow

On a nonempty compact manifold of positive dimension, scale each metric by
`(V₀ / V(t)) ^ (2 / n)` to fix its volume. The mean scalar curvature determines
the logarithmic derivative of this factor along a Ricci flow.

## References

* P. Topping, *Lectures on the Ricci Flow*, §1.2.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

local notation "Metric" =>
  ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)
local notation "Vol" => fun g : Metric ↦ riemannianTotalVolume I (WithMetric g)
local notation "dim" => (Module.finrank ℝ E : ℝ)

/-- The mean scalar curvature of a compact manifold for a given metric. -/
def averageScalarCurvature (g : Metric) : ℝ :=
  (∫ x : WithMetric g, g.scalarCurvature x.ofWithMetric
    ∂riemannianVolume I (WithMetric g)) / Vol g

/-- The total volume of a jointly smooth family on a compact manifold is smooth at a time
where the time domain contains a neighbourhood. -/
theorem IsSmoothMetricFamilyOn.contDiffAt_riemannianTotalVolume {g : ℝ → Metric} {s : Set ℝ}
    (hg : IsSmoothMetricFamilyOn g s) {t : ℝ} (ht : s ∈ 𝓝 t) :
    ContDiffAt ℝ ∞ (fun q ↦ Vol (g q)) t := by
  have : IsManifold I ((↑(⊤ : ℕ∞) : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
  have h := ContMDiffRiemannianMetric.contDiffAt_relativeVolume (g₀ := g t)
    (k := ⊤) (fun x ↦ (hg.contMDiffAt ht x).of_le (by simp))
  have htotal : (fun q ↦ Vol (g q)) =
      fun q ↦ (g t).relativeVolume (g q) + Vol (g t) := by
    funext q
    rw [ContMDiffRiemannianMetric.relativeVolume_eq_sub, sub_add_cancel]
  rw [htotal]
  exact h.add contDiffAt_const

/-- The metric scale whose effect on total volume is to replace the current volume by the
reference metric's volume in positive dimension. -/
def volumeNormalizationScale (g₀ g : Metric) : ℝ :=
  Real.exp ((2 / dim) * (Real.log (Vol g₀) - Real.log (Vol g)))

omit [T2Space M] in
/-- The volume normalization scale is positive. -/
theorem volumeNormalizationScale_pos (g₀ g : Metric) : 0 < volumeNormalizationScale g₀ g :=
  Real.exp_pos _

variable [Nonempty M]

/-- If the scalar curvature is constant, its mean is that constant. -/
theorem averageScalarCurvature_eq_const (g : Metric) {c : ℝ}
    (h : ∀ x, g.scalarCurvature x = c) : averageScalarCurvature g = c := by
  simp only [averageScalarCurvature, h, integral_const_riemannianVolume,
    mul_div_cancel_right₀ _ riemannianTotalVolume_pos.ne']

omit [T2Space M] in
/-- The metric scale is the volume ratio raised to the power two over the dimension. -/
theorem volumeNormalizationScale_eq_rpow (g₀ g : Metric) :
    volumeNormalizationScale g₀ g = (Vol g₀ / Vol g) ^ (2 / dim) := by
  have hg₀ : 0 < Vol g₀ := riemannianTotalVolume_pos
  have hg : 0 < Vol g := riemannianTotalVolume_pos
  rw [volumeNormalizationScale, Real.rpow_def_of_pos (div_pos hg₀ hg),
    Real.log_div hg₀.ne' hg.ne', mul_comm]

omit [T2Space M] in
/-- Rescaling a metric by its volume normalization scale gives the reference volume. -/
theorem riemannianTotalVolume_rescale_volumeNormalizationScale {g₀ g : Metric}
    (hdim : 0 < Module.finrank ℝ E) :
    Vol (g.rescale (fun _ ↦ volumeNormalizationScale g₀ g) contMDiff_const
      (fun _ ↦ volumeNormalizationScale_pos g₀ g)) = Vol g₀ := by
  have hn : dim ≠ 0 := by exact_mod_cast hdim.ne'
  have hg₀ : 0 < Vol g₀ := riemannianTotalVolume_pos
  have hg : 0 < Vol g := riemannianTotalVolume_pos
  simp only [WithMetric.riemannianTotalVolume_rescale, integral_const_riemannianVolume,
    volumeNormalizationScale_eq_rpow]
  rw [← Real.rpow_mul (div_pos hg₀ hg).le]
  have hexponent : (2 / dim) * (dim / 2) = 1 := by field_simp
  rw [hexponent, Real.rpow_one, div_mul_cancel₀ _ hg.ne']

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
    simpa only [averageScalarCurvature, neg_div] using hlog
  have h := ((hmean.const_sub (Real.log (Vol g₀))).const_mul (2 / dim)).exp
  convert h using 1 <;> simp only [volumeNormalizationScale]
  ring

/-- The normalization scale of a smooth metric family is smooth on an open time domain. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizationScale {g : ℝ → Metric} {s : Set ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (g₀ : Metric) :
    ContDiffOn ℝ ∞ (fun t ↦ volumeNormalizationScale g₀ (g t)) s := by
  have hvol : ContDiffOn ℝ ∞ (fun t ↦ Vol (g t)) s := fun _ ht ↦
    (hg.contDiffAt_riemannianTotalVolume (hs.mem_nhds ht)).contDiffWithinAt
  have hlog := hvol.log fun t _ ↦ (riemannianTotalVolume_pos (M := WithMetric (g t))).ne'
  exact (contDiffOn_const.mul (contDiffOn_const.sub hlog)).exp

/-- The normalized time elapsed from `t₀` is the integral of the positive metric scale. -/
def volumeNormalizedTime (g₀ : Metric) (g : ℝ → Metric) (t₀ t : ℝ) : ℝ :=
  ∫ q in t₀..t, volumeNormalizationScale g₀ (g q)

omit [T2Space M] [Nonempty M] in
/-- The normalized time at the reference time is zero. -/
@[simp]
theorem volumeNormalizedTime_self (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) :
    volumeNormalizedTime g₀ g t₀ t₀ = 0 :=
  intervalIntegral.integral_same

section TimeChange

/-- The normalized time runs at the rate prescribed by the metric scale. -/
theorem IsSmoothMetricFamilyOn.hasDerivAt_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    HasDerivAt (volumeNormalizedTime (I := I) (M := M) g₀ g t₀)
      (volumeNormalizationScale (I := I) (M := M) g₀ (g t)) t := by
  have ha := (hg.contDiffOn_volumeNormalizationScale hs g₀).continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    (ha.mono (hconv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
    (ha.stronglyMeasurableAtFilter hs t ht) (ha.continuousAt (hs.mem_nhds ht))

/-- The normalized time is smooth on the original time interval. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    ContDiffOn ℝ ∞ (volumeNormalizedTime (I := I) (M := M) g₀ g t₀) s := by
  have hderiv q (hq : q ∈ s) :=
    hg.hasDerivAt_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ hq
  exact (contDiffOn_infty_iff_deriv_of_isOpen hs).2
    ⟨fun q hq ↦ (hderiv q hq).differentiableAt.differentiableWithinAt,
      (hg.contDiffOn_volumeNormalizationScale hs g₀).congr fun q hq ↦ (hderiv q hq).deriv⟩

/-- The normalized time is strictly increasing on the original time interval. -/
theorem IsSmoothMetricFamilyOn.strictMonoOn_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    StrictMonoOn (volumeNormalizedTime (I := I) (M := M) g₀ g t₀) s := by
  apply strictMonoOn_of_deriv_pos hconv
    (hg.contDiffOn_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀).continuousOn
  intro q hq
  rw [(hg.hasDerivAt_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ (interior_subset hq)).deriv]
  exact volumeNormalizationScale_pos g₀ (g q)

private theorem hasStrictDerivAt_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    HasStrictDerivAt (volumeNormalizedTime (I := I) (M := M) g₀ g t₀)
      (volumeNormalizationScale (I := I) (M := M) g₀ (g t)) t := by
  have hd := hg.hasDerivAt_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ ht
  have hsm := (hg.contDiffOn_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀).contDiffAt
    (hs.mem_nhds ht)
  simpa only [hd.deriv] using hsm.hasStrictDerivAt_deriv (by simp)

/-- The normalized-time image of an open time interval is open. -/
theorem IsSmoothMetricFamilyOn.isOpen_image_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    IsOpen (volumeNormalizedTime (I := I) (M := M) g₀ g t₀ '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  rw [← (hasStrictDerivAt_volumeNormalizedTime (g₀ := g₀) hg hs hconv ht₀ hq).map_nhds_eq
    (volumeNormalizationScale_pos g₀ (g q)).ne']
  exact Filter.mem_map.2 <| mem_of_superset (hs.mem_nhds hq) fun _ hx ↦ mem_image_of_mem _ hx

/-- The normalized-time image of an open time interval is an interval. -/
theorem IsSmoothMetricFamilyOn.convex_image_volumeNormalizedTime
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    Convex ℝ (volumeNormalizedTime g₀ g t₀ '' s) :=
  (hconv.isPreconnected.image _ <|
    (hg.contDiffOn_volumeNormalizedTime hs hconv ht₀).continuousOn).convex

/-- Inverse of the normalized time on the image of the original time interval. -/
def volumeNormalizedTimeInv (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) : ℝ → ℝ :=
  Function.invFunOn (volumeNormalizedTime g₀ g t₀) s

omit [T2Space M] [Nonempty M] in
/-- Applying the time change to the inverse time on its image recovers the normalized time. -/
theorem volumeNormalizedTime_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ τ : ℝ}
    (hτ : τ ∈ volumeNormalizedTime g₀ g t₀ '' s) :
    volumeNormalizedTime g₀ g t₀ (volumeNormalizedTimeInv g₀ g t₀ s τ) = τ :=
  Function.invFunOn_eq hτ

/-- Applying the inverse time change to the normalized time recovers the original time. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedTimeInv_apply
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    volumeNormalizedTimeInv g₀ g t₀ s (volumeNormalizedTime g₀ g t₀ t) = t :=
  (hg.strictMonoOn_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀).injOn.leftInvOn_invFunOn ht

private theorem eventually_leftInverse_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ∀ᶠ q in 𝓝 t, volumeNormalizedTimeInv g₀ g t₀ s (volumeNormalizedTime g₀ g t₀ q) = q :=
  Filter.Eventually.mono (hs.mem_nhds ht) fun _ hq ↦
    hg.volumeNormalizedTimeInv_apply (g₀ := g₀) hs hconv ht₀ hq

/-- The inverse clock has derivative equal to the reciprocal of the metric scale. -/
theorem IsSmoothMetricFamilyOn.hasDerivAt_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    HasDerivAt (volumeNormalizedTimeInv g₀ g t₀ s)
      (volumeNormalizationScale g₀ (g t))⁻¹ (volumeNormalizedTime g₀ g t₀ t) :=
  ((hasStrictDerivAt_volumeNormalizedTime (g₀ := g₀) hg hs hconv ht₀ ht).to_local_left_inverse
    (volumeNormalizationScale_pos g₀ (g t)).ne'
    (eventually_leftInverse_volumeNormalizedTimeInv (g₀ := g₀) hg hs hconv ht₀ ht)).hasDerivAt

/-- The inverse time change is smooth on the normalized-time image. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    ContDiffOn ℝ ∞ (volumeNormalizedTimeInv g₀ g t₀ s) (volumeNormalizedTime g₀ g t₀ '' s) := by
  rintro _ ⟨q, hq, rfl⟩
  let clock := volumeNormalizedTime g₀ g t₀
  have hne := (volumeNormalizationScale_pos g₀ (g q)).ne'
  have hsderiv := (hasStrictDerivAt_volumeNormalizedTime (g₀ := g₀) hg hs hconv ht₀ hq)
    |>.hasStrictFDerivAt_equiv hne
  let e := hsderiv.toOpenPartialHomeomorph clock
  have he : (e : ℝ → ℝ) = clock := hsderiv.toOpenPartialHomeomorph_coe
  have htgt : clock q ∈ e.target := hsderiv.image_mem_toOpenPartialHomeomorph_target
  have hback : e.symm (clock q) = q :=
    (congrArg e.symm (congrFun he q).symm).trans
      (e.left_inv hsderiv.mem_toOpenPartialHomeomorph_source)
  have hinv : ContDiffAt ℝ ∞ e.symm (clock q) := by
    apply e.contDiffAt_symm_deriv hne htgt
    · rw [he, hback]
      exact hg.hasDerivAt_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀ hq
    · rw [he, hback]
      exact (hg.contDiffOn_volumeNormalizedTime (g₀ := g₀) hs hconv ht₀).contDiffAt
        (hs.mem_nhds hq)
  have hlocal := eventually_leftInverse_volumeNormalizedTimeInv (g₀ := g₀) hg hs hconv ht₀ hq
  exact (hinv.congr_of_eventuallyEq (hsderiv.localInverse_unique hlocal)).contDiffWithinAt

end TimeChange

/-- At each original time, rescale the metric to the reference volume. -/
def volumeNormalizedMetric (g₀ g : Metric) : Metric :=
  g.rescale (fun _ ↦ volumeNormalizationScale g₀ g) contMDiff_const
    (fun _ ↦ volumeNormalizationScale_pos g₀ g)

omit [T2Space M] [Nonempty M] in
/-- Normalizing a metric to its own volume leaves it unchanged. -/
@[simp]
theorem volumeNormalizedMetric_self (g : Metric) : volumeNormalizedMetric g g = g := by
  ext x u v
  simp [volumeNormalizedMetric, volumeNormalizationScale]

omit [T2Space M] in
/-- A normalized metric has the reference volume in positive dimension. -/
theorem riemannianTotalVolume_volumeNormalizedMetric (hdim : 0 < Module.finrank ℝ E)
    (g₀ g : Metric) : Vol (volumeNormalizedMetric g₀ g) = Vol g₀ :=
  riemannianTotalVolume_rescale_volumeNormalizationScale hdim

/-- A normalized flow is the rescaled metric family evaluated at the inverse time. -/
def volumeNormalizedFlow (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) : ℝ → Metric :=
  fun τ ↦ volumeNormalizedMetric g₀ (g (volumeNormalizedTimeInv g₀ g t₀ s τ))

section NormalizedFlow

/-- The normalized family at the new time is the rescaled metric at the original time. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedFlow_apply
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ t : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    volumeNormalizedFlow g₀ g t₀ s (volumeNormalizedTime g₀ g t₀ t) =
      volumeNormalizedMetric g₀ (g t) := by
  unfold volumeNormalizedFlow
  rw [hg.volumeNormalizedTimeInv_apply (g₀ := g₀) hs hconv ht₀ ht]

/-- The normalized family is jointly smooth on the image of the original time interval. -/
theorem IsSmoothMetricFamilyOn.isSmoothMetricFamilyOn_volumeNormalizedFlow
    {g₀ : Metric} {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    IsSmoothMetricFamilyOn (volumeNormalizedFlow g₀ g t₀ s)
      (volumeNormalizedTime g₀ g t₀ '' s) := by
  have hscaled := hg.rescale_const (hg.contDiffOn_volumeNormalizationScale hs g₀)
    (fun q ↦ volumeNormalizationScale_pos g₀ (g q))
  exact hscaled.comp (hg.contDiffOn_volumeNormalizedTimeInv (g₀ := g₀) hs hconv ht₀) <| by
    rintro _ ⟨q, hq, rfl⟩
    exact Function.invFunOn_apply_mem hq

/-- Choosing the initial metric as reference fixes the initial slice. -/
theorem IsSmoothMetricFamilyOn.volumeNormalizedFlow_initial
    {g : ℝ → Metric} {s : Set ℝ} {t₀ : ℝ}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s) (ht₀ : t₀ ∈ s) :
    volumeNormalizedFlow (g t₀) g t₀ s 0 = g t₀ := by
  have h := hg.volumeNormalizedFlow_apply (g₀ := g t₀) hs hconv ht₀ ht₀
  simpa using h

end NormalizedFlow

omit [T2Space M] in
/-- Every slice of the normalized family has the reference volume in positive dimension. -/
theorem riemannianTotalVolume_volumeNormalizedFlow (hdim : 0 < Module.finrank ℝ E)
    (g₀ : Metric) (g : ℝ → Metric) (t₀ : ℝ) (s : Set ℝ) (τ : ℝ) :
    Vol (volumeNormalizedFlow g₀ g t₀ s τ) = Vol g₀ :=
  riemannianTotalVolume_volumeNormalizedMetric hdim g₀ (g (volumeNormalizedTimeInv g₀ g t₀ s τ))

/-- A constant metric rescaling multiplies the mean scalar curvature by the reciprocal
of the positive scale. -/
theorem averageScalarCurvature_rescale_const (g : Metric) {c : ℝ} (hc : 0 < c) :
    averageScalarCurvature (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) =
      c⁻¹ * averageScalarCurvature g := by
  unfold averageScalarCurvature
  rw [WithMetric.integral_riemannianVolume_rescale
      (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).scalarCurvature]
  simp only [WithMetric.riemannianTotalVolume_rescale, integral_const_riemannianVolume,
    ContMDiffRiemannianMetric.scalarCurvature_rescale_const, smul_eq_mul, ← mul_assoc,
    integral_const_mul]
  have hscale := (Real.rpow_pos_of_pos hc (dim / 2)).ne'
  have hg : Vol g ≠ 0 := riemannianTotalVolume_pos.ne'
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

/-- Rescaling a compact Ricci flow to the reference volume and using the normalized time gives
the volume-normalized Ricci equation on the image of the original open interval. -/
theorem IsRicciFlowOn.isVolumeNormalizedRicciFlowOn_volumeNormalizedFlow
    {g : ℝ → Metric} {s : Set ℝ} (hflow : IsRicciFlowOn g s)
    (hs : IsOpen s) (hconv : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (g₀ : Metric) :
    IsVolumeNormalizedRicciFlowOn (volumeNormalizedFlow g₀ g t₀ s)
      (volumeNormalizedTime g₀ g t₀ '' s) := by
  let hg := hflow.isSmoothMetricFamilyOn
  refine ⟨hg.isSmoothMetricFamilyOn_volumeNormalizedFlow hs hconv ht₀, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ x u v
  let a := fun q ↦ volumeNormalizationScale g₀ (g q)
  let τ := volumeNormalizedTime g₀ g t₀ t
  have hint : t ∈ interior s := by simpa only [hs.interior_eq] using ht
  have heq := hg.volumeNormalizedTimeInv_apply (g₀ := g₀) hs hconv ht₀ ht
  have hinv := hg.hasDerivAt_volumeNormalizedTimeInv (g₀ := g₀) hs hconv ht₀ ht
  have hscale := hflow.hasDerivAt_volumeNormalizationScale g₀ hint
  have hmetric := (hflow.isRicciFlowAt hint).hasDerivAt x u v
  have hdiff := (hscale.mul hmetric).comp_of_eq τ hinv heq.symm
  have hRic :
      (volumeNormalizedMetric g₀ (g t)).ricciTensor x u v = (g t).ricciTensor x u v := by
    simp only [volumeNormalizedMetric, ContMDiffRiemannianMetric.ricciTensor_def,
      ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_rescale_const]
  have hmean :
      averageScalarCurvature (volumeNormalizedMetric g₀ (g t)) =
        (a t)⁻¹ * averageScalarCurvature (g t) :=
    averageScalarCurvature_rescale_const (g t) (volumeNormalizationScale_pos g₀ (g t))
  rw [hg.volumeNormalizedFlow_apply (g₀ := g₀) hs hconv ht₀ ht, hRic, hmean]
  apply HasDerivAt.hasDerivWithinAt
  have hnonzero : a t ≠ 0 := (volumeNormalizationScale_pos g₀ (g t)).ne'
  convert hdiff using 1
  · ext q
    simp [volumeNormalizedFlow, volumeNormalizedMetric, ContMDiffRiemannianMetric.rescale_inner]
  · simp only [volumeNormalizedMetric, ContMDiffRiemannianMetric.rescale_inner, a] at hnonzero ⊢
    field_simp
    ring

end TauCeti
