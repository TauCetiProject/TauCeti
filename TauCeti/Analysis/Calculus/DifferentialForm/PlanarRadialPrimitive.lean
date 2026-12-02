/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import TauCeti.Analysis.Complex.OperatorNorm

/-!
# The planar radial primitive

`TauCeti.planarRadialPrimitive` integrates the coordinate one-form `P dx + Q dy` along
straight segments from a fixed base point. It gives an explicit potential normalized
to zero at that point. On an open convex set, in particular on a disk, its real
derivative is `P dx + Q dy` when the two cross-partials agree.

`TauCeti.curveIntegral_segment_eq_planarRadialPrimitive` connects the coordinate
formula to Mathlib's segment curve integral, whose convex-set derivative theorem
yields `TauCeti.planarRadialPrimitive_hasFDerivAt` and the disk specialization
`TauCeti.planarRadialPrimitive_hasFDerivAt_of_mem_ball`.
-/

public section

noncomputable section

open MeasureTheory Metric Set

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coordinate radial integral of `P dx + Q dy` from the base point `a` to `z`. -/
def planarRadialPrimitive (P Q : ℂ → V) (a z : ℂ) : V :=
  (z - a).re • (∫ t : ℝ in (0)..1, P (a + t • (z - a))) +
    (z - a).im • (∫ t : ℝ in (0)..1, Q (a + t • (z - a)))

/-- The radial integral is the sum of the two interval integrals of the coefficients, each
weighted by the corresponding coordinate displacement. -/
theorem planarRadialPrimitive_def (P Q : ℂ → V) (a z : ℂ) :
    planarRadialPrimitive P Q a z =
      (z - a).re • (∫ t : ℝ in (0)..1, P (a + t • (z - a))) +
        (z - a).im • (∫ t : ℝ in (0)..1, Q (a + t • (z - a))) := by
  rw [planarRadialPrimitive]

/-- The radial integral of `P dx + Q dy` vanishes at its base point `a`. -/
@[simp] theorem planarRadialPrimitive_self (P Q : ℂ → V) (a : ℂ) :
    planarRadialPrimitive P Q a a = 0 := by
  simp only [planarRadialPrimitive_def, sub_self, Complex.zero_re, Complex.zero_im, zero_smul,
    add_zero]

/-- For coefficients continuous along the segment, the segment integral of `P dx + Q dy`
equals its coordinate radial integral. -/
theorem curveIntegral_segment_eq_planarRadialPrimitive {P Q : ℂ → V} {a z : ℂ}
    (hP : ContinuousOn P (segment ℝ a z)) (hQ : ContinuousOn Q (segment ℝ a z)) :
    curveIntegral (fun x ↦ Complex.reCLM.smulRight (P x) + Complex.imCLM.smulRight (Q x))
      (Path.segment a z) = planarRadialPrimitive P Q a z := by
  have hline (t : ℝ) : AffineMap.lineMap a z t = a + t • (z - a) :=
    (AffineMap.lineMap_apply_module' a z t).trans (add_comm _ _)
  have hInt (G : ℂ → V) (hG : ContinuousOn G (segment ℝ a z)) :
      IntervalIntegrable (fun t : ℝ ↦ G (a + t • (z - a))) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ G (AffineMap.lineMap a z t)) (Icc 0 1) :=
      hG.comp AffineMap.lineMap_continuous.continuousOn (fun _ ht ↦ lineMap_mem_segment ℝ a z ht)
    simpa only [hline] using hcont.intervalIntegrable_of_Icc zero_le_one
  rw [curveIntegral_segment, planarRadialPrimitive_def]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, hline, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_add ((hInt P hP).smul _) ((hInt Q hQ).smul _)

/-- On an open convex set containing the base point `a`, the coordinate radial integral
of differentiable coefficients `P` and `Q` has derivative `P dx + Q dy` if their
cross-partials agree. -/
theorem planarRadialPrimitive_hasFDerivAt [CompleteSpace V] {P Q : ℂ → V} {a z : ℂ} {s : Set ℂ}
    (hs : Convex ℝ s) (hso : IsOpen s) (ha : a ∈ s)
    (hP : DifferentiableOn ℝ P s) (hQ : DifferentiableOn ℝ Q s)
    (hclosed : ∀ x ∈ s, fderiv ℝ P x Complex.I = fderiv ℝ Q x 1) (hz : z ∈ s) :
    HasFDerivAt (planarRadialPrimitive P Q a)
      (Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z)) z := by
  let rePart : V →L[ℝ] ℂ →L[ℝ] V := StrongDual.smulRightL ℝ ℂ V Complex.reCLM
  let imPart : V →L[ℝ] ℂ →L[ℝ] V := StrongDual.smulRightL ℝ ℂ V Complex.imCLM
  let form (x : ℂ) : ℂ →L[ℝ] V := Complex.reCLM.smulRight (P x) + Complex.imCLM.smulRight (Q x)
  let dForm (x : ℂ) := rePart.comp (fderiv ℝ P x) + imPart.comp (fderiv ℝ Q x)
  suffices hd : HasFDerivWithinAt (fun y ↦ curveIntegral form (Path.segment a y)) (form z) s z by
    exact (hd.congr' (fun y hy ↦ (curveIntegral_segment_eq_planarRadialPrimitive
      (hP.continuousOn.mono (hs.segment_subset ha hy)) (hQ.continuousOn.mono
        (hs.segment_subset ha hy))).symm) hz).hasFDerivAt (hso.mem_nhds hz)
  refine hs.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (dω := dForm) ?_ ?_ ha hz
  · intro x hx
    have hnx := hso.mem_nhds hx
    have hform : (fun y ↦ rePart (P y) + imPart (Q y)) =
        (fun y ↦ Complex.reCLM.smulRight (P y) + Complex.imCLM.smulRight (Q y)) := by
      funext y
      ext1 w
      simp only [rePart, imPart, _root_.add_apply,
        ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
    rw [← hform]
    exact ((rePart.hasFDerivAt.comp x (hP.differentiableAt hnx).hasFDerivAt).add
      (imPart.hasFDerivAt.comp x (hQ.differentiableAt hnx).hasFDerivAt)).hasFDerivWithinAt
  · intro x hx u _ v _
    simp only [dForm, rePart, imPart, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    have expand (L : ℂ →L[ℝ] V) (w : ℂ) := L.apply_eq_re_smul_one_add_im_smul_I w
    rw [expand (fderiv ℝ P x) u, expand (fderiv ℝ Q x) u,
      expand (fderiv ℝ P x) v, expand (fderiv ℝ Q x) v, hclosed x hx]
    module

/-- On `ball a r`, the coordinate radial integral of differentiable coefficients `P` and `Q`
has derivative `P dx + Q dy` if their cross-partials agree. -/
theorem planarRadialPrimitive_hasFDerivAt_of_mem_ball [CompleteSpace V]
    {P Q : ℂ → V} {a z : ℂ} {r : ℝ}
    (hP : DifferentiableOn ℝ P (ball a r)) (hQ : DifferentiableOn ℝ Q (ball a r))
    (hclosed : ∀ x ∈ ball a r, fderiv ℝ P x Complex.I = fderiv ℝ Q x 1) (hz : z ∈ ball a r) :
    HasFDerivAt (planarRadialPrimitive P Q a)
      (Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z)) z :=
  planarRadialPrimitive_hasFDerivAt (convex_ball a r) isOpen_ball
    (mem_ball_self (pos_of_mem_ball hz)) hP hQ hclosed hz

end TauCeti
