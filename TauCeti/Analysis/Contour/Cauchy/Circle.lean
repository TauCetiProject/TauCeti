/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Cauchy integral lemmas on circles and concentric annuli

This file collects general circle-integral Cauchy lemmas that do not depend on Laurent series or
rectangles:

* the divided-difference identity `TauCeti.circleIntegral_dslope_eq` and the two-circle Cauchy
  formula on a closed annulus off a countable exceptional set
  (`two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable`);
* the signed-kernel conversion `TauCeti.Contour.circleIntegral_sub_inv_smul_eq_neg`;
* off-circle complex differentiability of `s ↦ ∮ w in C(c, r), (s - w)⁻¹ • f w`
  (`TauCeti.Contour.differentiableAt_circleIntegral_sub_inv_smul_left`), and of finite sums of
  such integrals off the circles `sphere ρ |r|`
  (`TauCeti.Contour.differentiableAt_sum_exteriorCauchy`);
* the annulus subtraction formula
  (`TauCeti.Contour.sub_two_pi_I_inv_smul_circleIntegral_sub_inv_smul_eq`) expressing
  `f w - (2πi)⁻¹ • ∮ z in C(c, r), (w - z)⁻¹ • f z` as the interior Cauchy integral over
  `C(c, R)`.

## Main results

* `TauCeti.circleIntegral_dslope_eq`
* `two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable`
* `TauCeti.Contour.circleIntegral_sub_inv_smul_eq_neg`
* `TauCeti.Contour.differentiableAt_circleIntegral_sub_inv_smul_left`
* `TauCeti.Contour.differentiableAt_sum_exteriorCauchy`
* `TauCeti.Contour.sub_two_pi_I_inv_smul_circleIntegral_sub_inv_smul_eq`

## Provenance

The divided-difference proof of the two-circle annulus Cauchy formula is adapted from Mathlib's
`Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable_aux`, by Yury Kudryashov,
from a disc to an annulus.
-/

public section

open Complex Set Metric Filter
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- For `f` valued in a complete complex normed space, a point `w` off the circle
`sphere c |ρ|` traced by `C(c, ρ)`, and `f` circle integrable on `C(c, ρ)`, the circle integral of
the divided difference `dslope f w` is the difference of the Cauchy integral
`∮ z in C(c, ρ), (z - w)⁻¹ • f z` and `(∮ z in C(c, ρ), (z - w)⁻¹) • f w`. -/
theorem circleIntegral_dslope_eq {f : ℂ → E} {c w : ℂ} {ρ : ℝ}
    (hf : CircleIntegrable f c ρ) (hw : w ∉ sphere c |ρ|) :
    (∮ z in C(c, ρ), dslope f w z) =
      (∮ z in C(c, ρ), (z - w)⁻¹ • f z) - (∮ z in C(c, ρ), (z - w)⁻¹) • f w := by
  have hi₁ : CircleIntegrable (fun z => (z - w)⁻¹ • f z) c ρ := by
    simpa only [zpow_neg_one] using hf.sub_zpow_smul (-1) hw
  have hi₂ : CircleIntegrable (fun z => (z - w)⁻¹ • f w) c ρ := by
    simpa only [zpow_neg_one] using (circleIntegrable_const (f w) c ρ).sub_zpow_smul (-1) hw
  rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub hi₁ hi₂]
  -- Compare the parametrized integrands over `[0, 2π]`: unlike `circleIntegral.integral_congr`,
  -- this needs no `0 ≤ ρ`, since `circleMap c ρ θ` lies on `sphere c |ρ|` for every real `ρ`.
  simp only [circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [eq_sub_of_add_eq (sub_inv_smul_eq_dslope_add_sub_inv_smul f
    (ne_of_mem_of_not_mem (circleMap_mem_sphere' c ρ θ) hw)).symm]

/-- The two-circle Cauchy formula on an annulus. The function is continuous on the closed
annulus and complex differentiable outside a countable exceptional set in the open annulus.
The evaluation point may belong to the exceptional set. For `r = 0` the annulus is the punctured
disc, the inner integral vanishes, and this is the Cauchy integral formula on `C(c, R)`. -/
theorem
    two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
    {f : ℂ → E} {c w : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    {s : Set ℂ} (hs : s.Countable) (hw : w ∈ ball c R \ closedBall c r)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    (2 * π * I : ℂ)⁻¹ •
        ((∮ z in C(c, R), (z - w)⁻¹ • f z) -
          ∮ z in C(c, r), (z - w)⁻¹ • f z) = f w := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [circleIntegral.integral_radius_zero, sub_zero]
    simp only [ball_zero, sdiff_empty, closedBall_zero] at hw hc hd
    exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (hs.insert c) hw.1 hc fun z hz ↦
        hd z ⟨⟨hz.1, fun h ↦ hz.2 (h ▸ mem_insert z s)⟩, fun h ↦ hz.2 (mem_insert_of_mem c h)⟩
  have hrw : r < dist w c := lt_of_not_ge hw.2
  have hrR : r ≤ R := (hrw.trans hw.1).le
  have hR : 0 < R := hr.trans_le hrR
  have hU : IsOpen (ball c R \ closedBall c r) := isOpen_ball.sdiff isClosed_closedBall
  have hUA : ball c R \ closedBall c r ⊆ closedBall c R \ ball c r :=
    fun _ hz => ⟨ball_subset_closedBall hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  have hA : closedBall c R \ ball c r ∈ 𝓝 w := mem_of_superset (hU.mem_nhds hw) hUA
  -- Mathlib's local Cauchy formula removes countable exceptions by continuity and closure.
  have hdf : DifferentiableAt ℂ f w := by
    obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hw)
    have hf := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
      (R := ⟨ε, hε.le⟩) hs (hc.mono (hεU.trans hUA))
      (fun z hz => hd z ⟨hεU (ball_subset_closedBall hz.1), hz.2⟩) hε
    exact hf.analyticAt.differentiableAt
  -- Fill the divided difference at w; Cauchy-Goursat permits the enlarged exceptional set.
  have hcd : ContinuousOn (dslope f w) (closedBall c R \ ball c r) :=
    (continuousOn_dslope hA).2 ⟨hc, hdf⟩
  have hid := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrR (hs.insert w) hcd (fun z hz =>
      (differentiableAt_dslope_of_ne
        (ne_of_mem_of_not_mem (mem_insert w s) hz.2).symm).2
          (hd z (sdiff_subset_sdiff_right (subset_insert w s) hz)))
  have hRA : sphere c R ⊆ closedBall c R \ ball c r := by
    intro z hz
    exact ⟨sphere_subset_closedBall hz, fun hzr =>
      (not_lt_of_ge hrR) ((mem_sphere.mp hz) ▸ hzr)⟩
  have hrA : sphere c r ⊆ closedBall c R \ ball c r := by
    intro z hz
    exact ⟨closedBall_subset_closedBall hrR (sphere_subset_closedBall hz),
      fun h => (ne_of_lt h) (mem_sphere.mp hz)⟩
  have hwR : w ∉ sphere c |R| := fun h => (ne_of_lt hw.1) (abs_of_pos hR ▸ mem_sphere.mp h)
  have hwr : w ∉ sphere c |r| := fun h => hw.2 (sphere_subset_closedBall (abs_of_pos hr ▸ h))
  rw [circleIntegral_dslope_eq ((hc.mono hRA).circleIntegrable hR.le) hwR,
    circleIntegral_dslope_eq ((hc.mono hrA).circleIntegrable hr.le) hwr,
    circleIntegral.integral_sub_inv_of_mem_ball hw.1,
    Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist hr.le hrw, zero_smul, sub_zero] at hid
  have hdiff : (∮ z in C(c, R), (z - w)⁻¹ • f z) -
      (∮ z in C(c, r), (z - w)⁻¹ • f z) = (2 * π * I : ℂ) • f w :=
    sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hid).trans (add_comm _ _))
  rw [hdiff, inv_smul_smul₀ (by simp [Real.pi_ne_zero])]

namespace Contour

omit [CompleteSpace E] in
/-- Reversing the sign in the Cauchy kernel negates the circle integral:
`∮ w in C(c, r), (z - w)⁻¹ • f w = -(∮ w in C(c, r), (w - z)⁻¹ • f w)`. -/
theorem circleIntegral_sub_inv_smul_eq_neg (f : ℂ → E) (c z : ℂ) (r : ℝ) :
    (∮ w in C(c, r), (z - w)⁻¹ • f w) = -(∮ w in C(c, r), (w - z)⁻¹ • f w) := by
  calc ∮ w in C(c, r), (z - w)⁻¹ • f w
      = ∮ w in C(c, r), (-1 : ℂ) • ((w - z)⁻¹ • f w) := by
        simp only [circleIntegral]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        congr 1
        rw [neg_one_smul, ← neg_smul, ← inv_neg, neg_sub]
    _ = (-1 : ℂ) • ∮ w in C(c, r), (w - z)⁻¹ • f w :=
        circleIntegral.integral_smul _ _ _ _
    _ = -(∮ w in C(c, r), (w - z)⁻¹ • f w) := neg_one_smul _ _

omit [CompleteSpace E] in
/-- The exterior Cauchy integral `s ↦ ∮ w in C(c, r), (s - w)⁻¹ • f w` is complex
differentiable at every point off `sphere c |r|`. If `f` is not circle integrable, the integral
vanishes near such a point. -/
theorem differentiableAt_circleIntegral_sub_inv_smul_left {f : ℂ → E} {c z : ℂ} {r : ℝ}
    (hz : z ∉ sphere c |r|) :
    DifferentiableAt ℂ (fun s ↦ ∮ w in C(c, r), (s - w)⁻¹ • f w) z := by
  by_cases hf : CircleIntegrable f c r
  · rw [funext fun s ↦ circleIntegral_sub_inv_smul_eq_neg f c s r]
    exact (hasDerivAt_circleIntegral_sub_inv_smul hf hz).differentiableAt.neg
  refine (differentiableAt_const (0 : E)).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hz] with s hs
  refine circleIntegral.integral_undef fun hi ↦ hf ?_
  refine (circleIntegrable_congr fun w hw ↦ ?_).1 ((hi.sub_zpow_smul 1 hs).neg)
  rw [Pi.neg_apply, zpow_one, smul_smul, ← neg_sub s w, neg_mul,
    mul_inv_cancel₀ (sub_ne_zero.2 (ne_of_mem_of_not_mem hw hs).symm), neg_smul, one_smul, neg_neg]

omit [CompleteSpace E] in
/-- The sum of the exterior Cauchy integrals
`s ↦ ∑ ρ ∈ Q, (2πi)⁻¹ • ∮ w in C(ρ, r), (s - w)⁻¹ • f w` is complex differentiable at every
point off the circles `sphere ρ |r|`, `ρ ∈ Q`. -/
theorem differentiableAt_sum_exteriorCauchy {f : ℂ → E} {Q : Finset ℂ} {r : ℝ} {z : ℂ}
    (hz : ∀ ρ ∈ Q, z ∉ sphere ρ |r|) :
    DifferentiableAt ℂ
      (fun s ↦ ∑ ρ ∈ Q, (2 * π * I : ℂ)⁻¹ • ∮ w in C(ρ, r), (s - w)⁻¹ • f w) z :=
  DifferentiableAt.fun_sum fun ρ hρ ↦
    (differentiableAt_circleIntegral_sub_inv_smul_left (hz ρ hρ)).const_smul _

/-- **Annulus subtraction formula.** On the open annulus `ball c R \ closedBall c r` (`0 ≤ r`), if
`f` is continuous on `closedBall c R \ ball c r` and complex differentiable outside a countable
set `s` in `ball c R \ closedBall c r`, then subtracting from `f w` the exterior Cauchy integral
over `C(c, r)` normalized by `(2πi)⁻¹`, `(2πi)⁻¹ • ∮ z in C(c, r), (w - z)⁻¹ • f z`, leaves the
interior Cauchy integral over `C(c, R)` with the same normalization,
`(2πi)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z`, even at points `w` of `s`. -/
theorem sub_two_pi_I_inv_smul_circleIntegral_sub_inv_smul_eq
    {f : ℂ → E} {c w : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    {s : Set ℂ} (hs : s.Countable) (hw : w ∈ ball c R \ closedBall c r)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    f w - (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (w - z)⁻¹ • f z =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z := by
  have hann :=
    two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
      hr hs hw hc hd
  rw [← hann, smul_sub, circleIntegral_sub_inv_smul_eq_neg, smul_neg]
  abel

end Contour

end TauCeti
