/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import TauCeti.Probability.Distributions.Gaussian.Planar.Comparison
import TauCeti.Probability.Distributions.Gaussian.Planar.LargeGap
import TauCeti.Probability.Distributions.Gaussian.Planar.PerimeterGap
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Continuous

/-!
# Planar Gaussian perimeter comparison for narrow hypographs

Let an even concave profile on `(-w,w)` bound a hypograph of the same Gaussian mass
as the centered strip of half-width `p`. When `w² ≤ p² + log 4`, the Gaussian perimeter
of the hypograph times `w` is at least the Gaussian perimeter of the strip times `p`.
The hypograph’s half-perimeter is the half-graph integral plus the contribution of one
vertical side. The slope can be unbounded near the endpoints.

The comparison follows Latała and Oleszkiewicz's deformation by filling vertical lines.
On each compact subinterval of `[0,w)` the perimeter gap is absolutely continuous.
The radial gap estimate rules out the exceptional range in the derivative comparison.
The resulting almost everywhere derivative bound suffices even for profiles with corners.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace TauCeti.Probability.GaussianPlanar

variable {w : ℝ} {f : ℝ → ℝ}

private theorem absolutelyContinuousOnInterval_perimeterGap {a b : ℝ}
    (hf : Measurable f) (hac : AbsolutelyContinuousOnInterval f a b)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      √(1 + (deriv f t) ^ 2)) volume a w) (hb : b ∈ uIcc a w) :
    AbsolutelyContinuousOnInterval (perimeterGap w f) a b := by
  have hB : AbsolutelyContinuousOnInterval (boundaryIntegral w f) a b := by
    rw [boundaryIntegral_def]
    exact (hi.absolutelyContinuousOnInterval_intervalIntegral_left right_mem_uIcc).mono
      (uIcc_subset_uIcc_left hb)
  have hr := absolutelyContinuousOnInterval_stripRadius (w := w) (b := a) hf
  have ha := hr.mono (uIcc_subset_uIcc_left hb)
  have hφ : ContDiff ℝ 1 (gaussianPDFReal 0 1) := contDiff_gaussianPDFReal _ _
  have hx : AbsolutelyContinuousOnInterval (fun x ↦ x) a b :=
    contDiffOn_id.absolutelyContinuousOnInterval
  have h1 : AbsolutelyContinuousOnInterval (fun _ ↦ (1 : ℝ)) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hΦ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).comp_absolutelyContinuousOnInterval hac
  rw [perimeterGap_def]
  exact ((hB.const_mul w).add ((hx.mul (h1.sub hΦ)).mul
    hφ.contDiffOn.absolutelyContinuousOnInterval)).sub
      (ha.mul (ha.comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt))

-- Integrate on a compact interval first. Absolute continuity of the profile is only
-- needed on that interval, although the graph integral extends all the way to w.
private theorem perimeterGap_le_of_le {a b : ℝ} (hf : Measurable f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) (hac : AbsolutelyContinuousOnInterval f a b)
    (hanti : AntitoneOn f (Ico a w))
    (hgap : ∀ x ∈ Ioo a b, f x ≤ 3 / 2 ∨ stripRadius w f x ^ 2 - x ^ 2 ≤ f x ^ 2 + 3 / 2) :
    perimeterGap w f b ≤ perimeterGap w f a := by
  have hi := intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn
    (w := w) (b := a) (f := f) (by
      rw [uIoo_of_le (hab.trans hb)]
      exact hanti.mono Ioo_subset_Ico_self)
  have hG := absolutelyContinuousOnInterval_perimeterGap hf hac hi (Icc_subset_uIcc ⟨hab, hb⟩)
  rw [← sub_nonpos, ← hG.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  apply integral_nonpos_of_ae
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hac.ae_differentiableAt, hi.ae_hasDerivAt_intervalIntegral_left right_mem_uIcc]
    with x hdx hB hx
  have hxw := hx.2.trans_le hb
  rw [← boundaryIntegral_def] at hB
  exact deriv_perimeterGap_nonpos_of_le (ha.trans hx.1.le) hxw.le
    (hanti.mono (Ico_subset_Ico_left hx.1.le)) (hgap x hx) hf
    (hdx (Icc_subset_uIcc ⟨hx.1.le, hx.2.le⟩)) (hB (Icc_subset_uIcc ⟨hx.1.le, hxw.le⟩))

/-- For an even concave profile in the narrow range, filling successive vertical lines
makes the weighted perimeter gap nonincreasing, including across corners. -/
theorem antitoneOn_perimeterGap_of_sq_le (hconc : ConcaveOn ℝ (Ioo (-w) w) f)
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t)
    (hstrip : w ^ 2 ≤ stripRadius w f 0 ^ 2 + log 4) :
    AntitoneOn (perimeterGap w f) (Ico 0 w) := by
  classical
  -- Values outside the open strip play no role in the deformation.
  let g := (Ioo (-w) w).piecewise f 0
  have hg : Measurable g := (hconc.continuousOn isOpen_Ioo).measurable_piecewise
    continuousOn_const measurableSet_Ioo
  have hgf : EqOn g f (Ioo (-w) w) := piecewise_eqOn _ _ _
  have hsub : Ico 0 w ⊆ Ioo (-w) w := fun x hx ↦ ⟨by linarith [hx.1, hx.2], hx.2⟩
  have htail {x} (hx : x ∈ Ico 0 w) : EqOn g f (uIoo x w) := by
    rw [uIoo_of_le hx.2.le]
    exact hgf.mono (Ioo_subset_Ioo_left (hsub hx).1.le)
  have hanti : AntitoneOn f (Ico 0 w) :=
    (hconc.quasiconcaveOn.antitoneOn_of_even (fun _ ht ↦ ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩)
      heven).mono fun _ ht ↦ ⟨hsub ht, ht.1⟩
  refine AntitoneOn.congr (f₁ := perimeterGap w g) ?_
    (fun _ hx ↦ perimeterGap_congr (hgf (hsub hx)) (htail hx))
  intro a ha b hb hab
  have hI : uIcc a b ⊆ Ioo (-w) w := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Ioo (hsub ha).1 hb.2
  obtain ⟨_, hK⟩ :=
    ((hconc.locallyLipschitzOn isOpen_Ioo).mono hI).exists_lipschitzOnWith_of_compact
      isCompact_uIcc
  refine perimeterGap_le_of_le hg ha.1 hab hb.2.le
    (hK.absolutelyContinuousOnInterval.congr (hgf.symm.mono hI))
    ((hanti.congr (hgf.symm.mono hsub)).mono (Ico_subset_Ico_left ha.1)) ?_
  intro x hx
  have hx' : x ∈ Ico 0 w := ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩
  rw [hgf (hsub hx'), stripRadius_congr (htail hx')]
  exact or_iff_not_imp_left.mpr fun hy ↦
    stripRadius_sq_sub_sq_le_of_concaveOn hconc heven hx' (le_of_not_ge hy) hstrip

/-- **Gaussian width–perimeter comparison in the narrow range.** If the squared half-width
of an even concave hypograph exceeds that of its equal-mass strip by at most `log 4`,
then the strip has no larger width times perimeter. Both perimeters are divided by two.
The limiting vertical mass `c` accounts for the side at `w` and vanishes when the profile
tends to minus infinity. -/
theorem stripRadius_mul_gaussianPDFReal_le_of_sq_le {c : ℝ} (hw : 0 ≤ w)
    (hconc : ConcaveOn ℝ (Ioo (-w) w) f) (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hstrip : w ^ 2 ≤ stripRadius w f 0 ^ 2 + log 4) :
    stripRadius w f 0 * gaussianPDFReal 0 1 (stripRadius w f 0) ≤
      w * (boundaryIntegral w f 0 + c * gaussianPDFReal 0 1 w) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp
  have hanti : AntitoneOn f (uIoo 0 w) := by
    rw [uIoo_of_le hw.le]
    exact (hconc.quasiconcaveOn.antitoneOn_of_even (fun _ ht ↦
      ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩) heven).mono fun _ ht ↦
        ⟨⟨by linarith [ht.1], ht.2⟩, ht.1.le⟩
  simpa using stripRadius_mul_gaussianPDFReal_le_of_antitoneOn_perimeterGap hw
    (intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn hanti) hlim
    (antitoneOn_perimeterGap_of_sq_le hconc heven hstrip)

end TauCeti.Probability.GaussianPlanar
