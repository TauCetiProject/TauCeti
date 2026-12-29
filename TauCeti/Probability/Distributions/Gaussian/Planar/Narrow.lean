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
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local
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

/-- For an even concave profile in the narrow range, filling successive vertical lines
makes the weighted perimeter gap nonincreasing, including across corners. -/
theorem antitoneOn_perimeterGap_of_sq_le (hconc : ConcaveOn ℝ (Ioo (-w) w) f)
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t)
    (hstrip : w ^ 2 ≤ stripRadius w f 0 ^ 2 + log 4) :
    AntitoneOn (perimeterGap w f) (Ico 0 w) := by
  have hsub : Ico 0 w ⊆ Ioo (-w) w := fun x hx ↦ ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hanti : AntitoneOn f (Ico 0 w) :=
    (hconc.quasiconcaveOn.antitoneOn_of_even (fun _ ht ↦ ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩)
      heven).mono fun _ ht ↦ ⟨hsub ht, ht.1⟩
  intro a ha b hb hab
  refine perimeterGap_le_of_le ha.1 hab hb.2.le
    ((hconc.locallyLipschitzOn isOpen_Ioo).locallyAbsolutelyContinuousOn
      |>.absolutelyContinuousOnInterval ordConnected_Ioo (hsub ha) (hsub hb))
    (hanti.mono (Ico_subset_Ico_left ha.1)) fun x hx ↦ ?_
  exact or_iff_not_imp_left.mpr fun hy ↦ stripRadius_sq_sub_sq_le_of_concaveOn hconc heven
    ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩ (le_of_not_ge hy) hstrip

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
