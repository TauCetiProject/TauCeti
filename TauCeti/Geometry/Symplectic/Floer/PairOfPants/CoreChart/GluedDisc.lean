/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The output cylinder and glued disc of the pair of pants

The core chart `TauCeti.Floer.pairOfPantsCoreChart`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart`) sweeps out the truncation `S₀` of the
pair of pants `S = ℂ ∖ {0, 1}` at height `0`, from the collared concatenation of the end loops of
the inputs `0` and `1` at height `0` (`s = 0`) to the output circle `‖w‖ = 2` (`s = 1`). At
`s = 1` it runs once clockwise around `‖w‖ = 2`, like the end loop `t ↦ 2 e^{-2πit}` of the output
at height `0`, but parametrized by the angle about `1/2` along smooth transitions rather than
uniformly in the angle about `0`.

The **output cylinder** `TauCeti.Floer.pairOfPantsOutputCylinder` compares the two loops. It is a
smooth map of the cylinder into the output circle
(`TauCeti.Floer.contDiff_pairOfPantsOutputCylinder`,
`TauCeti.Floer.norm_symm_pairOfPantsOutputCylinder`) from the output loop of the core chart at
`s = 0` (`TauCeti.Floer.pairOfPantsOutputCylinder_mk_zero`) to the output end loop at height `0`
at `s = 1` (`TauCeti.Floer.pairOfPantsOutputCylinder_mk_one`). Seen from `1/2`, the points of the
output circle are those at the distance `R θ = TauCeti.Floer.pairOfPantsOuterRadius θ` on the ray
at the angle `θ`, so a loop in the circle is determined by a lift of its angle about `1/2`; the
output cylinder interpolates affinely between such lifts for the two loops, which both decrease by
`2π` over a period. Under the exchange `w ↦ 1 - w` of the two inputs the output cylinder goes over
into itself turned by half a period, up to the straight-line homotopy, which stays in `S`
(`TauCeti.Floer.segment_const_sub_pairOfPantsOutputCylinder_subset`).

For a map `u` of the pair of pants into a manifold `M`:

* **The output cylinder.** If `u` is `C²` on `S`, then `u` composed with the output cylinder is a
  cylinder from the loop of `u` along the output loop of the core chart to the loop of `u` along
  the output end at height `0` (`TauCeti.Floer.isLoopCylinder_comp_pairOfPantsOutputCylinder`).
  Since the output cylinder runs in a circle, its integral vanishes for every two-form
  (`TauCeti.Floer.rectangleIntegral_comp_pairOfPantsOutputCylinder`, an instance of
  `TauCeti.rectangleIntegral_comp_real`).
* **The glued disc of the output end loop.** Place the input maps side by side, then attach the
  core and its output cylinder to obtain `TauCeti.Floer.pairOfPantsGluedDisc`. If `u` is `C²`
  on `S` and the input caps have a common centre and seam, the glued disc caps the height-zero
  output end loop with that centre (`TauCeti.Floer.isLoopCylinder_pairOfPantsGluedDisc`).
  The area identity requires `u` to be `C¹` on `S` and the input maps to be `C¹`, share their seam
  and match the input loops at `s = 1` for `t ∈ [0, 1]`. For a continuous two-form `φ`, the area
  is the sum of the two input areas minus the integral of `u^* φ` over `S₀`
  (`TauCeti.Floer.rectangleIntegral_pairOfPantsGluedDisc`).

This is the form in which the topological term `∫ u^* ω` of the energy identity of a Floer pair of
pants is expressed through caps: on `S₀` it is the area of the caps of the input end loops minus
the area of the cap of the output end loop obtained by gluing them to `u`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and the energy of its solutions.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the action of glued caps.
-/

public section

noncomputable section

open Set Real Function MeasureTheory Manifold TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-! ### From the output loop of the core chart to the output end loop -/

private theorem contDiff_pairOfPantsOutputLinePoint_one {n : ℕ∞} :
    ContDiff ℝ n (pairOfPantsOutputLinePoint 1) :=
  contDiff_pairOfPantsOutputLinePoint contDiff_const contDiff_id fun θ ↦
    (pairOfPantsOutputLine_discriminant_pos (k := 1) (by norm_num) θ).ne'

/-- The angle about `1/2` of the output loop of the core chart: a smooth lift, decreasing by `2π`
over each period. -/
private def coreOutputAngle (t : ℝ) : ℝ :=
  -(π / 2) - 2 * π * pairOfPantsCoreLoopParam t

private theorem contDiff_coreOutputAngle {n : ℕ∞} : ContDiff ℝ n coreOutputAngle := by
  unfold coreOutputAngle
  exact contDiff_const.sub (contDiff_const.mul contDiff_pairOfPantsCoreLoopParam)

private theorem coreOutputAngle_add_one (t : ℝ) :
    coreOutputAngle (t + 1) = coreOutputAngle t - 2 * π := by
  rw [coreOutputAngle, coreOutputAngle, pairOfPantsCoreLoopParam_add_one]
  ring

/-- The number `2 - e^{2πit}/2`, which is `e^{2πit} (w - 1/2)` for the point `w = 2e^{-2πit}` of
the output end loop at height `0`. -/
private def endOutputOffset (t : ℝ) : ℂ :=
  2 - Complex.exp (↑(2 * π * t) * Complex.I) / 2

private theorem re_endOutputOffset_pos (t : ℝ) : 0 < (endOutputOffset t).re := by
  have h := Complex.re_le_norm (Complex.exp (↑(2 * π * t) * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I] at h
  simp only [endOutputOffset, Complex.sub_re, Complex.re_ofNat, Complex.div_ofNat_re]
  linarith

private theorem contDiff_endOutputOffset {n : ℕ∞} : ContDiff ℝ n endOutputOffset := by
  unfold endOutputOffset
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

private theorem endOutputOffset_add_one (t : ℝ) : endOutputOffset (t + 1) = endOutputOffset t := by
  have hshift : (↑(2 * π * (t + 1)) : ℂ) * Complex.I =
      ↑(2 * π * t) * Complex.I + 2 * π * Complex.I := by push_cast; ring
  rw [endOutputOffset, endOutputOffset, hshift, Complex.exp_periodic]

/-- The angle about `1/2` of the output end loop `t ↦ 2e^{-2πit}` at height `0`: a smooth lift,
decreasing by `2π` over each period. -/
private def endOutputAngle (t : ℝ) : ℝ :=
  -(2 * π * t) + (Complex.log (endOutputOffset t)).im

private theorem contDiff_endOutputAngle {n : ℕ∞} : ContDiff ℝ n endOutputAngle := by
  refine (contDiff_const.mul contDiff_id).neg.add (contDiff_iff_contDiffAt.2 fun t ↦ ?_)
  have hlog := (Complex.contDiffAt_log (n := n)
    (Complex.mem_slitPlane_iff.2 (.inl (re_endOutputOffset_pos t)))).restrict_scalars ℝ
  exact Complex.imCLM.contDiff.contDiffAt.comp t
    (hlog.comp t contDiff_endOutputOffset.contDiffAt)

private theorem endOutputAngle_add_one (t : ℝ) :
    endOutputAngle (t + 1) = endOutputAngle t - 2 * π := by
  rw [endOutputAngle, endOutputAngle, endOutputOffset_add_one]
  ring

/-- The output end loop at height `0` is the output circle at the angle `endOutputAngle t` about
`1/2`. -/
private theorem pairOfPantsOutputLinePoint_endOutputAngle (t : ℝ) :
    pairOfPantsOutputLinePoint 1 (endOutputAngle t) = endChart Puncture.inf (0, t) := by
  have he : Complex.exp (↑(2 * π * t) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  -- The end loop is `2 e⁻¹` for `e = e^{2πit}`, and `2 e⁻¹ - 1/2 = e⁻¹ (2 - e/2)`.
  have hend : Puncture.inf.cylindricalEndLift (↑(0 : ℝ) + ↑t * Complex.I) =
      2 * (Complex.exp (↑(2 * π * t) * Complex.I))⁻¹ := by
    rw [Puncture.cylindricalEndLift_inf, ← Complex.exp_neg]
    beta_reduce
    congr 2
    push_cast
    ring
  have hcirc : circleMap (1 / 2 : ℂ) ‖endOutputOffset t‖ (endOutputAngle t) =
      2 * (Complex.exp (↑(2 * π * t) * Complex.I))⁻¹ := by
    have hexp : Complex.exp (↑(endOutputAngle t) * Complex.I) =
        (Complex.exp (↑(2 * π * t) * Complex.I))⁻¹ *
          Complex.exp (↑(Complex.arg (endOutputOffset t)) * Complex.I) := by
      rw [endOutputAngle, Complex.log_im, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [circleMap, hexp, mul_left_comm, Complex.norm_mul_exp_arg_mul_I, endOutputOffset]
    field_simp
    ring
  have hr : pairOfPantsOuterRadius (endOutputAngle t) = ‖endOutputOffset t‖ :=
    pairOfPantsOuterRadius_eq_of_norm_circleMap (norm_nonneg _) <| by
      rw [hcirc, norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I]
      norm_num
  rw [pairOfPantsOutputLinePoint_one, hr, hcirc, endChart_mk, hend]

/-- The angle about `1/2` along the output cylinder: the affine interpolation between the angles
of the output loop of the core chart and of the output end loop. -/
private def outputCylinderAngle (z : ℝ × ℝ) : ℝ :=
  (1 - z.1) * coreOutputAngle z.2 + z.1 * endOutputAngle z.2

private theorem contDiff_outputCylinderAngle {n : ℕ∞} : ContDiff ℝ n outputCylinderAngle := by
  unfold outputCylinderAngle
  exact ((contDiff_const.sub contDiff_fst).mul (contDiff_coreOutputAngle.comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_endOutputAngle.comp contDiff_snd))

/-- The **output cylinder** of the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates
`ℝ × ℝ ≃ ℂ`: a smooth map, `1`-periodic in its second variable, into the output circle `‖w‖ = 2`
of `S`, from the output loop of the core chart `TauCeti.Floer.pairOfPantsCoreChart` at `s = 0`
to the end loop `t ↦ 2 e^{-2πit}` of the output end at height `0` at `s = 1`. Both loops run
once clockwise around the circle: the end loop is uniform in the angle about `0`, while the output
loop of the core chart moves through the angle about `1/2` along smooth transitions. The output
cylinder interpolates the angles about `1/2` of their points. -/
def pairOfPantsOutputCylinder (z : ℝ × ℝ) : ℝ × ℝ :=
  pairOfPantsOutputLinePoint 1 (outputCylinderAngle z)

/-- The output cylinder is `1`-periodic in its second variable. -/
@[simp]
theorem pairOfPantsOutputCylinder_apply_add_one (s t : ℝ) :
    pairOfPantsOutputCylinder (s, t + 1) = pairOfPantsOutputCylinder (s, t) := by
  have h : (1 - s) * (coreOutputAngle t - 2 * π) + s * (endOutputAngle t - 2 * π) + 2 * π =
      (1 - s) * coreOutputAngle t + s * endOutputAngle t := by ring
  rw [pairOfPantsOutputCylinder, pairOfPantsOutputCylinder, outputCylinderAngle,
    outputCylinderAngle, coreOutputAngle_add_one, endOutputAngle_add_one, ← h,
    (periodic_pairOfPantsOutputLinePoint 1) _]

/-- The output cylinder is smooth. -/
theorem contDiff_pairOfPantsOutputCylinder {n : ℕ∞} : ContDiff ℝ n pairOfPantsOutputCylinder :=
  contDiff_pairOfPantsOutputLinePoint_one.comp contDiff_outputCylinderAngle

/-- The output cylinder runs in the output circle `‖w‖ = 2`. -/
theorem norm_symm_pairOfPantsOutputCylinder (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (pairOfPantsOutputCylinder z)‖ = 2 :=
  norm_symm_pairOfPantsOutputLinePoint
    (pairOfPantsOutputLine_discriminant_pos (k := 1) (by norm_num) (outputCylinderAngle z)).le

/-- The output cylinder takes values in the pair of pants. -/
theorem pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal (z : ℝ × ℝ) :
    pairOfPantsOutputCylinder z ∈ thricePuncturedSphereReal :=
  mem_thricePuncturedSphereReal_of_two_le_norm (norm_symm_pairOfPantsOutputCylinder z).ge

open Puncture in
/-- The output cylinder lies at height at most `0` on every end. -/
theorem fst_positiveEndCoord_pairOfPantsOutputCylinder_nonpos (p : Puncture) (z : ℝ × ℝ) :
    (positiveEndCoord p (pairOfPantsOutputCylinder z)).1 ≤ 0 := by
  have hn := norm_symm_pairOfPantsOutputCylinder z
  rcases eq_or_ne p inf with rfl | hp
  · refine fst_positiveEndCoord_inf_le_of_norm_le (fun h ↦ ?_) (by rw [hn]; simp)
    rw [h, norm_zero] at hn
    norm_num at hn
  rw [fst_positiveEndCoord, endSign_eq_one hp, one_mul]
  refine re_endCoord_nonpos_of_le_norm_sub_endCenter hp ?_
  have := norm_sub_norm_le (Complex.equivRealProdCLM.symm (pairOfPantsOutputCylinder z))
    p.endCenter
  linarith [p.norm_endCenter_le_one]

/-- **The output cylinder starts at the output loop of the core chart.** -/
theorem pairOfPantsOutputCylinder_mk_zero (t : ℝ) :
    pairOfPantsOutputCylinder (0, t) = pairOfPantsCoreChart (1, t) := by
  simp only [pairOfPantsOutputCylinder, outputCylinderAngle, sub_zero, one_mul, zero_mul, add_zero,
    coreOutputAngle, pairOfPantsCoreChart_mk_one_eq_pairOfPantsOutputLinePoint]

/-- **The output cylinder ends at the output end loop at height `0`.** -/
theorem pairOfPantsOutputCylinder_mk_one (t : ℝ) :
    pairOfPantsOutputCylinder (1, t) = endChart Puncture.inf (0, t) := by
  simp only [pairOfPantsOutputCylinder, outputCylinderAngle, sub_self, zero_mul, one_mul,
    zero_add, pairOfPantsOutputLinePoint_endOutputAngle]

/-! ### The input exchange along the output cylinder -/

private theorem abs_log_im_le_of_norm_sub_two_le {w : ℂ} (hw : ‖w - 2‖ ≤ 1 / 2) :
    |(Complex.log w).im| ≤ π / 6 := by
  have him : |w.im| ≤ 1 / 2 := by simpa using (Complex.abs_im_le_norm (w - 2)).trans hw
  have hre : 3 / 2 ≤ w.re := by
    have h := (abs_le.1 ((Complex.abs_re_le_norm (w - 2)).trans hw)).1
    simp only [Complex.sub_re, Complex.re_ofNat] at h
    linarith
  have hn : 3 / 2 ≤ ‖w‖ := hre.trans (Complex.re_le_norm w)
  have hq : |w.im / ‖w‖| ≤ 1 / 2 := by
    rw [abs_div, abs_norm, div_le_iff₀ (by linarith)]
    linarith
  have h₆ : Real.arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [Complex.log_im, Complex.arg_of_re_nonneg (by linarith), abs_le, ← h₆, ← Real.arcsin_neg]
  exact ⟨Real.monotone_arcsin (abs_le.1 hq).1, Real.monotone_arcsin (abs_le.1 hq).2⟩

private theorem coreOutputAngle_add_half (t : ℝ) :
    coreOutputAngle (t + 1 / 2) = coreOutputAngle t - π := by
  rw [coreOutputAngle, coreOutputAngle, pairOfPantsCoreLoopParam_add_half]
  ring

/-- Half a period later, the angle about `1/2` of the output end loop has decreased by `π`, up to
an angle of at most `π / 3`. -/
private theorem abs_endOutputAngle_add_half_sub_le (t : ℝ) :
    |endOutputAngle (t + 1 / 2) - (endOutputAngle t - π)| ≤ π / 3 := by
  have h (t : ℝ) : |(Complex.log (endOutputOffset t)).im| ≤ π / 6 := by
    refine abs_log_im_le_of_norm_sub_two_le (le_of_eq ?_)
    rw [endOutputOffset, sub_sub_cancel_left, norm_neg, norm_div, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [show endOutputAngle (t + 1 / 2) - (endOutputAngle t - π) =
    (Complex.log (endOutputOffset (t + 1 / 2))).im - (Complex.log (endOutputOffset t)).im by
      rw [endOutputAngle, endOutputAngle]; ring]
  exact (abs_sub _ _).trans (by linarith [h t, h (t + 1 / 2)])

/-- A segment between points at distances more than `1` from `1/2`, at angles which differ by at
most `π / 3`, lies in the pair of pants. -/
private theorem combo_circleMap_half_ne {ρ₁ ρ₂ θ δ a b : ℝ} (h₁ : 1 < ρ₁) (h₂ : 1 < ρ₂)
    (hδ : |δ| ≤ π / 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {w : ℂ} (hw : w = 0 ∨ w = 1) :
    a • circleMap (1 / 2 : ℂ) ρ₁ θ + b • circleMap (1 / 2) ρ₂ (θ + δ) ≠ w := by
  intro h
  -- Compare the components in the direction of the bisecting angle.
  set φ := θ + δ / 2
  have hcos : 1 / 2 < Real.cos (δ / 2) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (δ / 2), abs_div, abs_two]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hre := congrArg (fun z : ℂ ↦ (z.re - 1 / 2) * Real.cos φ + z.im * Real.sin φ) h
  simp only [circleMap, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at hre
  norm_num at hre
  have hc₁ : Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ = Real.cos (δ / 2) := by
    rw [← Real.cos_sub, show θ - φ = -(δ / 2) by simp only [φ]; ring, Real.cos_neg]
  have hc₂ : Real.cos (θ + δ) * Real.cos φ + Real.sin (θ + δ) * Real.sin φ =
      Real.cos (δ / 2) := by
    rw [← Real.cos_sub, show θ + δ - φ = δ / 2 by simp only [φ]; ring]
  have hl : (a * ρ₁ + b * ρ₂) * Real.cos (δ / 2) =
      (w.re - 1 / 2) * Real.cos φ + w.im * Real.sin φ := by
    rw [← hre]
    linear_combination (-(a * ρ₁)) * hc₁ - b * ρ₂ * hc₂ - Real.cos φ / 2 * hab
  have hρ : 1 ≤ a * ρ₁ + b * ρ₂ := by nlinarith
  have hφ := abs_le.1 (Real.abs_cos_le_one φ)
  rcases hw with rfl | rfl <;> norm_num at hl <;> nlinarith

/-- **The input exchange along the output cylinder.** The exchange `w ↦ 1 - w` carries the output
cylinder to the output cylinder turned by half a period, up to a deformation in the pair of pants:
for `0 ≤ s ≤ 1` the segment from `1 - w` to `w'`, for the points `w` and `w'` of the output cylinder
at `(s, t)` and `(s, t + 1/2)`, lies in the pair of pants. -/
theorem segment_const_sub_pairOfPantsOutputCylinder_subset {s : ℝ} (hs : s ∈ Icc 0 1) (t : ℝ) :
    segment ℝ ((1, 0) - pairOfPantsOutputCylinder (s, t))
        (pairOfPantsOutputCylinder (s, t + 1 / 2)) ⊆ thricePuncturedSphereReal := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  set β := outputCylinderAngle (s, t)
  set δ := s * (endOutputAngle (t + 1 / 2) - (endOutputAngle t - π))
  have hβ : outputCylinderAngle (s, t + 1 / 2) = β - π + δ := by
    simp only [β, δ, outputCylinderAngle, coreOutputAngle_add_half]
    ring
  have hδ : |δ| ≤ π / 3 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_endOutputAngle_add_half_sub_le t)
  have hexp : Complex.exp (((β - π : ℝ) : ℂ) * Complex.I) = -Complex.exp (β * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have hw : Complex.equivRealProdCLM.symm (a • ((1, 0) - pairOfPantsOutputCylinder (s, t)) +
      b • pairOfPantsOutputCylinder (s, t + 1 / 2)) =
      a • circleMap (1 / 2 : ℂ) (pairOfPantsOuterRadius β) (β - π) +
        b • circleMap (1 / 2) (pairOfPantsOuterRadius (β - π + δ)) (β - π + δ) := by
    rw [map_add, map_smul, map_smul, Complex.equivRealProdCLM_symm_prodMk_zero_sub,
      pairOfPantsOutputCylinder, pairOfPantsOutputCylinder, hβ, pairOfPantsOutputLinePoint_one,
      pairOfPantsOutputLinePoint_one, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    congr 2
    rw [circleMap, circleMap, hexp]
    push_cast
    ring
  rw [mem_thricePuncturedSphereReal_iff, hw]
  have key {w : ℂ} (hw : w = 0 ∨ w = 1) :=
    combo_circleMap_half_ne (θ := β - π) (one_lt_pairOfPantsOuterRadius β)
      (one_lt_pairOfPantsOuterRadius (β - π + δ)) hδ ha hb hab hw
  exact ⟨key (.inl rfl), key (.inr rfl)⟩

section Manifold

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The output cylinder has zero area.** For a map `u` of the pair of pants into a manifold `M`
which is `C¹` on `S`, and every two-form `φ` on `M`, the integral of `φ` over `u` composed with
the output cylinder vanishes, since the output cylinder runs in a circle. -/
theorem rectangleIntegral_comp_pairOfPantsOutputCylinder {φ : RoughForm I M F 2}
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (a b : ℝ × ℝ) :
    rectangleIntegral φ (u ∘ pairOfPantsOutputCylinder) a b = 0 := by
  have hγ : ContMDiff 𝓘(ℝ) I 1 (u ∘ pairOfPantsOutputLinePoint 1) :=
    hu.comp_contMDiff contDiff_pairOfPantsOutputLinePoint_one.contMDiff fun θ ↦
      mem_thricePuncturedSphereReal_of_two_le_norm
        (norm_symm_pairOfPantsOutputLinePoint
          (pairOfPantsOutputLine_discriminant_pos (k := 1) (by norm_num) θ).le).ge
  exact rectangleIntegral_comp_real φ (hγ.mdifferentiable one_ne_zero)
    (contDiff_outputCylinderAngle.differentiable one_ne_zero) a b

private theorem contMDiff_comp_pairOfPantsOutputCylinder {n : ℕ∞} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (u ∘ pairOfPantsOutputCylinder) :=
  hu.comp_contMDiff contDiff_pairOfPantsOutputCylinder.contMDiff
    pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal

/-- **The output cylinder as a cylinder.** For a map `u` of the pair of pants into a manifold `M`
which is `C²` on `S`, the composite of `u` with the output cylinder is a cylinder from the loop of
`u` along the output loop of the core chart to the loop of `u` along the output end at height
`0`. -/
theorem isLoopCylinder_comp_pairOfPantsOutputCylinder {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal) :
    IsLoopCylinder I (u ∘ pairOfPantsOutputCylinder) (fun t ↦ u (pairOfPantsCoreChart (1, t)))
      fun t ↦ u (endChart Puncture.inf (0, t)) where
  contMDiff := contMDiff_comp_pairOfPantsOutputCylinder hu
  apply_add_one z := by
    simp only [Function.comp_apply, pairOfPantsOutputCylinder_apply_add_one]
  apply_zero t := by rw [Function.comp_apply, pairOfPantsOutputCylinder_mk_zero]
  apply_one t := by rw [Function.comp_apply, pairOfPantsOutputCylinder_mk_one]

omit [TopologicalSpace M] in
/-- A map followed by the core of `u` ends where the output cylinder of `u` starts. -/
private theorem rectangleTrans_comp_pairOfPantsCoreChart_mk_one (w u : ℝ × ℝ → M) (t : ℝ) :
    rectangleTrans w (u ∘ pairOfPantsCoreChart) (1, t) =
      (u ∘ pairOfPantsOutputCylinder) (0, t) := by
  rw [rectangleTrans_apply_one, Function.comp_apply, Function.comp_apply,
    pairOfPantsOutputCylinder_mk_zero]

/-! ### Discs of the output end loop glued from discs of the input end loops -/

/-- The **disc of the output end loop glued from discs of the input end loops** along a map `u`
of the pair of pants: the maps `D₀` and `D₁`, discs bounding the loops of `u` along the input ends
`0` and `1` at height `0`, placed side by side, followed by the core of `u` and by its output
cylinder. If `u` is `C²` on the pair of pants and the input discs have a common centre and seam,
the glued disc has that centre and bounds the loop of `u` along the output end at height `0`
(`TauCeti.Floer.isLoopCylinder_pairOfPantsGluedDisc`). -/
def pairOfPantsGluedDisc (D₀ D₁ u : ℝ × ℝ → M) : ℝ × ℝ → M :=
  rectangleTrans (rectangleTrans (loopwiseTrans D₀ D₁) (u ∘ pairOfPantsCoreChart))
    (u ∘ pairOfPantsOutputCylinder)

omit [TopologicalSpace M] in
theorem pairOfPantsGluedDisc_def (D₀ D₁ u : ℝ × ℝ → M) :
    pairOfPantsGluedDisc D₀ D₁ u =
      rectangleTrans (rectangleTrans (loopwiseTrans D₀ D₁) (u ∘ pairOfPantsCoreChart))
        (u ∘ pairOfPantsOutputCylinder) :=
  (rfl)

omit [TopologicalSpace M] in
/-- The glued disc ends at `s = 1` at the loop of `u` along the output end at height `0`. -/
@[simp]
theorem pairOfPantsGluedDisc_mk_one (D₀ D₁ u : ℝ × ℝ → M) (t : ℝ) :
    pairOfPantsGluedDisc D₀ D₁ u (1, t) = u (endChart Puncture.inf (0, t)) := by
  rw [pairOfPantsGluedDisc_def, rectangleTrans_apply_one, Function.comp_apply,
    pairOfPantsOutputCylinder_mk_one]

/-- **The glued disc is `Cⁿ`.** Let `u` be a map of the pair of pants into a manifold `M`, `Cⁿ` on
`S`, and let `D₀` and `D₁` be `Cⁿ` maps sharing their seam. If at `s = 1` the maps match the
height-zero input loops of `u` for `t ∈ [0, 1]`, the glued disc is `Cⁿ`. -/
theorem contMDiff_pairOfPantsGluedDisc {n : ℕ∞} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t ∈ Icc 0 1, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t ∈ Icc 0 1, D₁ (1, t) = u (endChart Puncture.one (0, t))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (pairOfPantsGluedDisc D₀ D₁ u) := by
  exact contMDiff_rectangleTrans (contMDiff_rectangleTrans (contMDiff_loopwiseTrans hD₀ hD₁ h₀₁ h₁₀)
    (contMDiff_comp_pairOfPantsCoreChart hu)
    (loopwiseTrans_mk_one_eq_comp_pairOfPantsCoreChart h₀ h₁))
    (contMDiff_comp_pairOfPantsOutputCylinder hu)
    (rectangleTrans_comp_pairOfPantsCoreChart_mk_one _ u)

/-- **The glued disc is a disc of the output end loop.** Let `u` be a map of the pair of pants
into a manifold `M`, `C²` on `S`, and let `D₀` and `D₁` be discs centred at a common point `x`
bounding the loops of `u` along the input ends `0` and `1` at height `0`, which share their seam,
`D₀ (s, 1) = D₁ (s, 0)` for all `s`. Then the glued disc is a disc centred at `x`
bounding the loop of `u` along the output end at height `0`. -/
theorem isLoopCylinder_pairOfPantsGluedDisc {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M} {x : M}
    (hD₀ : IsLoopCylinder I D₀ (fun _ ↦ x) fun t ↦ u (endChart Puncture.zero (0, t)))
    (hD₁ : IsLoopCylinder I D₁ (fun _ ↦ x) fun t ↦ u (endChart Puncture.one (0, t)))
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) :
    IsLoopCylinder I (pairOfPantsGluedDisc D₀ D₁ u) (fun _ ↦ x)
      fun t ↦ u (endChart Puncture.inf (0, t)) := by
  -- The loopwise concatenation of the two constant loops at `x` is the constant loop at `x`.
  have hx : (fun t ↦ loopwiseTrans (fun _ : ℝ × ℝ ↦ x) (fun _ ↦ x) (0, t)) = fun _ ↦ x :=
    funext fun _ ↦ Set.mem_singleton_iff.1 <|
      loopwiseTrans_mem (fun _ _ ↦ Set.mem_singleton x) (fun _ _ ↦ Set.mem_singleton x)
  have hloop := hD₀.loopwiseTrans hD₁ h₀₁
    (Function.apply_seam_symm_of_periodic_snd hD₀.apply_add_one hD₁.apply_add_one h₀₁)
  rw [hx] at hloop
  exact (hloop.trans (isLoopCylinder_comp_pairOfPantsCoreChart hu)).trans
    (isLoopCylinder_comp_pairOfPantsOutputCylinder hu)

/-- **The area of the glued disc.** Let `u` be a map of the pair of pants into a manifold `M`,
`C¹` on `S`, and let `D₀` and `D₁` be `C¹` maps sharing their seam. At `s = 1` they match the
height-zero input loops of `u` for `t ∈ [0, 1]`. Then for every continuous
two-form `φ` the integral of `φ` over the glued disc is the sum of the integrals over `D₀` and
`D₁` minus the integral of `u^* φ` over the truncation `S₀` at height `0`. With
`TauCeti.Floer.isLoopCylinder_pairOfPantsGluedDisc`, this is the area of the cap of the output
end loop at height `0` obtained by gluing caps of the input end loops to `u`. -/
theorem rectangleIntegral_pairOfPantsGluedDisc [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t ∈ Icc 0 1, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t ∈ Icc 0 1, D₁ (1, t) = u (endChart Puncture.one (0, t))) :
    rectangleIntegral φ (pairOfPantsGluedDisc D₀ D₁ u) (0, 0) (1, 1) =
      rectangleIntegral φ D₀ (0, 0) (1, 1) + rectangleIntegral φ D₁ (0, 0) (1, 1) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hfirst := contMDiff_rectangleTrans (contMDiff_loopwiseTrans hD₀ hD₁ h₀₁ h₁₀)
    (contMDiff_comp_pairOfPantsCoreChart hu)
    (loopwiseTrans_mk_one_eq_comp_pairOfPantsCoreChart h₀ h₁)
  rw [pairOfPantsGluedDisc, rectangleIntegral_rectangleTrans hφ hfirst
      (contMDiff_comp_pairOfPantsOutputCylinder hu)
      (rectangleTrans_comp_pairOfPantsCoreChart_mk_one _ u) 0 1,
    rectangleIntegral_comp_pairOfPantsOutputCylinder hu,
    rectangleIntegral_rectangleTrans_loopwiseTrans_comp_pairOfPantsCoreChart hφ hu hD₀ hD₁ h₀₁ h₁₀
      h₀ h₁, add_zero]

end Manifold

end TauCeti.Floer
