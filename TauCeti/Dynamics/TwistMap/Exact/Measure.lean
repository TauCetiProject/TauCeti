/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.Exact.Area
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Exact maps of the strip preserve the measure `ρ dx dy`

Let `F` be a homeomorphism of the open strip `ℝ × J` onto itself, of class `C¹` there, which is
exact for the primitive `λ = g dx` (`TauCeti.IsExactForPrimitive`), with `g` differentiable on the
strip and `ρ = ∂_y g > 0` there. Then `F` preserves the measure `ρ dx dy` on the strip
(`TauCeti.IsExactForPrimitive.map_withDensity_eq_self`): Lebesgue measure restricted to `ℝ × J`,
with density `ρ`. This applies in particular to exact monotone twist maps
(`TauCeti.IsMonotoneTwistMap`). Off the strip the measure vanishes and the values of `F` carry no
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

/-- **Exact maps preserve `ρ dx dy`.** Let `F` be a homeomorphism of the open strip `ℝ × J` onto
itself, of class `C¹` there and exact for the primitive `λ = g dx`, with `g` differentiable on
the strip and `ρ = ∂_y g` positive there. Then `F` preserves the measure `ρ dx dy` on the strip:
Lebesgue measure restricted to `ℝ × J`, with density `ρ`. -/
theorem IsExactForPrimitive.map_withDensity_eq_self {g : ℝ × ℝ → ℝ}
    (hex : IsExactForPrimitive ℓ J F g) (hJ : IsOpen J) (hs : F.source = univ ×ˢ J)
    (ht : F.target = univ ×ˢ J)
    (hC : ContDiffOn ℝ 1 F (univ ×ˢ J)) (hg : DifferentiableOn ℝ g (univ ×ˢ J))
    (hρ : ∀ p ∈ univ ×ˢ J, 0 < fderiv ℝ g p (0, 1)) :
    ((volume.restrict (univ ×ˢ J)).withDensity fun p => ENNReal.ofReal (fderiv ℝ g p (0, 1))).map
        F =
      (volume.restrict (univ ×ˢ J)).withDensity fun p => ENNReal.ofReal (fderiv ℝ g p (0, 1)) := by
  set U : Set (ℝ × ℝ) := univ ×ˢ J
  set ρ : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (fderiv ℝ g p (0, 1))
  have hU : IsOpen U := isOpen_univ.prod hJ
  have hc : ContinuousOn F U := by simpa only [hs] using F.continuousOn
  have hmaps : MapsTo F U U := by simpa only [hs, ht] using F.mapsTo
  have himage : F '' U = U := by rw [← hs, F.image_source_eq_target, ht, hs]
  rw [Measure.map_withDensity_eq_restrict_image volume (volume.withDensity ρ) hU.measurableSet
    hc.domRestrict.measurable fun s hs' hsU => ?_, himage, restrict_withDensity hU.measurableSet]
  have hd : ∀ x ∈ s, HasFDerivWithinAt F (fderiv ℝ F x) s x := fun x hx =>
    ((hC.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsU hx))).hasFDerivAt.hasFDerivWithinAt
  rw [withDensity_apply' _ (F '' s), lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs' hd
    ((by simpa only [hs] using F.injOn : InjOn F U).mono hsU)]
  refine setLIntegral_congr_fun hs' fun x hx => ?_
  have hxU := hsU hx
  have hFx : F x ∈ U := hmaps hxU
  have h := hex.fderiv_apply_zero_one_mul_det hJ hxU (hC.contDiffAt (hU.mem_nhds hxU))
    (hg.differentiableAt (hU.mem_nhds hxU)) (hg.differentiableAt (hU.mem_nhds hFx))
  have hρx := hρ x hxU
  have hρF := hρ (F x) hFx
  have hdet : 0 < (fderiv ℝ F x).det := by
    by_contra hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hρF.le (not_lt.1 hneg)]
  simp only [ρ]
  rw [abs_of_pos hdet, ← ENNReal.ofReal_mul hdet.le, mul_comm, h]

end TauCeti
