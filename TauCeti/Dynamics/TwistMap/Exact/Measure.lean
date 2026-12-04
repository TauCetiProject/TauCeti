/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.Exact.Area
public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# Exact monotone twist maps preserve the measure `ρ dx dy`

Let `F` be a monotone twist map of the open strip `ℝ × J` (`TauCeti.IsMonotoneTwistMap`) which is
exact for the primitive `λ = g dx` (`TauCeti.IsExactForPrimitive`), with `g` differentiable on the
strip and `ρ = ∂_y g > 0` there. Then `F` preserves the measure `ρ dx dy` on the strip
(`TauCeti.IsMonotoneTwistMap.map_withDensity_of_isExactForPrimitive`): Lebesgue measure restricted
to `ℝ × J`, with density `ρ`. Off the strip the measure vanishes and the values of `F` carry no
meaning, so the statement is `Measure.map F μ = μ`, which uses only that `F` is measurable almost
everywhere for `μ`.

The proof is the change of variables formula for the `C¹` bijection `F` of the strip: pointwise,
`ρ(F p) · det DF(p) = ρ(p)` (`TauCeti.IsExactForPrimitive.fderiv_apply_zero_one_mul_det`), and
since both densities are positive so is the Jacobian determinant. For `ρ ≡ 1`, `g = y` this is the
preservation of `dx dy`.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau, Vol. 1*,
  Astérisque 103–104, 1983, Chapitre I, §4.3.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ℓ : ℝ} {J : Set ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- The part of a preimage under a twist lift that lies in the strip is measurable. -/
theorem IsOpenStripTwistLift.measurableSet_preimage_inter (hF : IsOpenStripTwistLift ℓ J F)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) : MeasurableSet (F ⁻¹' B ∩ univ ×ˢ J) := by
  classical
  have hc : ContinuousOn F (univ ×ˢ J) := by simpa only [hF.source_eq] using F.continuousOn
  have hm : Measurable ((univ ×ˢ J).piecewise F fun _ => (0 : ℝ × ℝ)) :=
    hc.measurable_piecewise continuousOn_const hF.isOpen_strip.measurableSet
  have h : F ⁻¹' B ∩ univ ×ˢ J = (univ ×ˢ J).piecewise F (fun _ => (0 : ℝ × ℝ)) ⁻¹' B ∩
      univ ×ˢ J := by
    ext p
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨by rwa [piecewise_eq_of_mem _ _ _ hp], hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨by rwa [piecewise_eq_of_mem _ _ _ hp] at h, hp⟩
  rw [h]
  exact (hm hB).inter hF.isOpen_strip.measurableSet

/-- **Exact monotone twist maps preserve `ρ dx dy`.** Let `F` be a monotone twist map of the
open strip `ℝ × J`, exact for the primitive `λ = g dx`, with `g` differentiable on the strip and
`ρ = ∂_y g` positive there. Then `F` preserves the measure `ρ dx dy` on the strip: Lebesgue
measure restricted to `ℝ × J`, with density `ρ`. -/
theorem IsMonotoneTwistMap.map_withDensity_of_isExactForPrimitive {g : ℝ × ℝ → ℝ}
    (hF : IsMonotoneTwistMap ℓ J F) (hex : IsExactForPrimitive ℓ J F g)
    (hg : DifferentiableOn ℝ g (univ ×ˢ J)) (hρ : ∀ p ∈ univ ×ˢ J, 0 < fderiv ℝ g p (0, 1)) :
    ((volume.restrict (univ ×ˢ J)).withDensity fun p => ENNReal.ofReal (fderiv ℝ g p (0, 1))).map
        F =
      (volume.restrict (univ ×ˢ J)).withDensity fun p => ENNReal.ofReal (fderiv ℝ g p (0, 1)) := by
  set U : Set (ℝ × ℝ) := univ ×ˢ J
  set ρ : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (fderiv ℝ g p (0, 1))
  have hU : IsOpen U := hF.isOpen_strip
  have hc : ContinuousOn F U := by simpa only [U, hF.source_eq] using F.continuousOn
  have hae : AEMeasurable F ((volume.restrict U).withDensity ρ) :=
    (hc.aemeasurable hU.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  ext B hB
  set s := F ⁻¹' B ∩ U
  have hs : MeasurableSet s := hF.measurableSet_preimage_inter hB
  have hd : ∀ x ∈ s, HasFDerivWithinAt F (fderiv ℝ F x) s x := fun x hx =>
    ((hF.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx.2)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn F s := by
    have h : InjOn F F.source := F.toPartialEquiv.injOn
    rw [hF.source_eq] at h
    exact h.mono inter_subset_right
  have himage : F '' s = B ∩ U := by
    have h : F '' F.source = F.target := F.toPartialEquiv.image_source_eq_target
    rw [hF.source_eq, hF.target_eq] at h
    rw [image_preimage_inter, h]
  rw [Measure.map_apply_of_aemeasurable hae hB, withDensity_apply _ hB,
    withDensity_apply' _ (F ⁻¹' B), Measure.restrict_restrict hB,
    Measure.restrict_restrict' hU.measurableSet, ← himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj]
  refine (setLIntegral_congr_fun hs fun x hx => ?_).symm
  have hFx : F x ∈ U := hF.mapsTo hx.2
  have hC : ContDiffAt ℝ 1 F x := hF.contDiffOn.contDiffAt (hU.mem_nhds hx.2)
  have h := hex.fderiv_apply_zero_one_mul_det hF.isOpen hx.2 hC
    (hg.differentiableAt (hU.mem_nhds hx.2)) (hg.differentiableAt (hU.mem_nhds hFx))
  have hρx := hρ x hx.2
  have hρF := hρ (F x) hFx
  have hdet : 0 < (fderiv ℝ F x).det := by
    by_contra hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hρF.le (not_lt.1 hneg)]
  simp only [ρ]
  rw [abs_of_pos hdet, ← ENNReal.ofReal_mul hdet.le, mul_comm, h]

end TauCeti
