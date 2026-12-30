/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UnitDisc.Coordinates
import TauCeti.Topology.Homeomorph.Prod

/-!
# The closed unit disc and its upper half

The homeomorphism compresses each vertical segment of the closed unit disc onto its upper half.
It fixes the upper semicircle and sends the lower semicircle to the real diameter. These
boundary formulas give the two parts of the boundary needed when attaching discs along an edge.

## Main declarations

* `TauCeti.closedUnitDiscUpperHalfHomeomorph` maps the closed unit disc onto its closed upper half.
* `TauCeti.coe_closedUnitDiscUpperHalfHomeomorph_apply` gives its coordinate formula, with
  projection rules `TauCeti.re_closedUnitDiscUpperHalfHomeomorph_apply` and
  `TauCeti.im_closedUnitDiscUpperHalfHomeomorph_apply`.
* `TauCeti.closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonneg` and
  `TauCeti.closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonpos` give the formulas on the
  upper and lower semicircles.
* `TauCeti.im_closedUnitDiscUpperHalfHomeomorph_apply_eq_zero_iff` characterizes the preimage of
  the real diameter under the upper half-disc parametrization.

## References

The vertical rescaling and boundary formulas follow the PaperLib contributors' construction in
`PaperLib/Topology/SurfaceMappingClass/DiskPolygon.lean`, released under the Apache License 2.0.
[google-deepmind/formal-papers at commit `e40841e338ca701766205118b02a9f4339ceef94`](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/DiskPolygon.lean).
-/

public section

noncomputable section

namespace TauCeti

private def verticalCompression : ℂ ≃ₜ ℂ :=
  let coords := Complex.equivRealProdCLM.toHomeomorph
  let shear := Homeomorph.prodShear (Homeomorph.refl ℝ)
    (fun x ↦ (Equiv.subRight (√(1 - x ^ 2))).symm.trans (Equiv.divRight₀ 2 two_ne_zero))
    (by
      simp only [Equiv.trans_apply, Equiv.subRight_symm_apply, Equiv.divRight₀_apply]
      fun_prop)
    (by
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.subRight_apply,
        Equiv.divRight₀_symm_apply]
      fun_prop)
  (coords.trans shear).trans coords.symm

private theorem verticalCompression_apply (z : ℂ) :
    verticalCompression z = ⟨z.re, (z.im + √(1 - z.re ^ 2)) / 2⟩ := by
  simp only [verticalCompression, Homeomorph.trans_apply, Homeomorph.prodShear_apply,
    Homeomorph.refl_apply, id_eq, ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.coe_symm_toHomeomorph, Complex.equivRealProdCLM_apply,
    Equiv.trans_apply, Equiv.subRight_symm_apply, Equiv.divRight₀_apply,
    Complex.equivRealProdCLM_symm_apply, Complex.mk_eq_add_mul_I]

/-- The homeomorphism from the closed unit disc to its closed upper half that sends
`(x, y)` to `(x, (y + √(1 - x ^ 2)) / 2)`. -/
def closedUnitDiscUpperHalfHomeomorph :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im}) := by
  refine verticalCompression.subtype fun z ↦ ?_
  simp only [verticalCompression_apply, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Complex.mem_closedUnitDisc_iff]
  let h := √(1 - z.re ^ 2)
  have hlo : 0 ≤ (z.im + h) / 2 ↔ -h ≤ z.im := by
    rw [le_div_iff₀ zero_lt_two, zero_mul, neg_le_iff_add_nonneg]
  have hhi : (z.im + h) / 2 ≤ h ↔ z.im ≤ h := by
    rw [div_le_iff₀ zero_lt_two, mul_two, add_le_add_iff_right]
  constructor
  · rintro ⟨hre, hlow, hupp⟩
    have him := hlo.mpr hlow
    exact ⟨⟨hre, (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans him, hhi.mpr hupp⟩, him⟩
  · rintro ⟨⟨hre, -, hupp⟩, him⟩
    exact ⟨hre, hlo.mp him, hhi.mp hupp⟩

/-- The rescaling keeps the real coordinate and averages the imaginary coordinate with
the height of the upper semicircle at that real coordinate. -/
theorem coe_closedUnitDiscUpperHalfHomeomorph_apply (z : Metric.closedBall (0 : ℂ) 1) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ) =
      ⟨(z : ℂ).re, ((z : ℂ).im + √(1 - (z : ℂ).re ^ 2)) / 2⟩ := by
  rw [closedUnitDiscUpperHalfHomeomorph, Homeomorph.subtype_apply_coe, verticalCompression_apply]

/-- The homeomorphism preserves the real coordinate. -/
@[simp]
theorem re_closedUnitDiscUpperHalfHomeomorph_apply (z : Metric.closedBall (0 : ℂ) 1) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ).re = (z : ℂ).re := by
  rw [coe_closedUnitDiscUpperHalfHomeomorph_apply]

/-- The homeomorphism averages the imaginary coordinate with the upper semicircle height. -/
@[simp]
theorem im_closedUnitDiscUpperHalfHomeomorph_apply (z : Metric.closedBall (0 : ℂ) 1) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ).im =
      ((z : ℂ).im + √(1 - (z : ℂ).re ^ 2)) / 2 := by
  rw [coe_closedUnitDiscUpperHalfHomeomorph_apply]

/-- The homeomorphism fixes the upper semicircle pointwise. -/
theorem closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonneg {z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) (him : 0 ≤ (z : ℂ).im) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ) = (z : ℂ) := by
  rw [coe_closedUnitDiscUpperHalfHomeomorph_apply, Complex.sqrt_one_sub_sq_re_eq_abs_im hz,
    abs_of_nonneg him]
  exact Complex.ext rfl (add_self_div_two _)

/-- On the lower semicircle the homeomorphism gives the real coordinate on the diameter. -/
theorem closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonpos {z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) (him : (z : ℂ).im ≤ 0) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ) = ((z : ℂ).re : ℂ) := by
  rw [coe_closedUnitDiscUpperHalfHomeomorph_apply, Complex.sqrt_one_sub_sq_re_eq_abs_im hz,
    abs_of_nonpos him]
  exact Complex.ext rfl (by simp)

/-- Under the upper half-disc parametrization, points of the lower semicircle are exactly the
points sent to the real diameter. -/
theorem im_closedUnitDiscUpperHalfHomeomorph_apply_eq_zero_iff
    (z : Metric.closedBall (0 : ℂ) 1) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ).im = 0 ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0 := by
  constructor
  · intro hz
    have hre := (Complex.mem_closedUnitDisc_iff.mp z.property).1
    rw [im_closedUnitDiscUpperHalfHomeomorph_apply, div_eq_zero_iff] at hz
    have hheight : (z : ℂ).im = -√(1 - (z : ℂ).re ^ 2) :=
      eq_neg_iff_add_eq_zero.mpr (hz.resolve_right two_ne_zero)
    have hsq : (z : ℂ).im ^ 2 = 1 - (z : ℂ).re ^ 2 := by
      rw [hheight, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hre)]
    rw [← Complex.sq_norm_sub_sq_re, sub_left_inj] at hsq
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq),
      hheight.trans_le (neg_nonpos.mpr (Real.sqrt_nonneg _))⟩
  · rintro ⟨hz, him⟩
    rw [closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonpos hz him, Complex.ofReal_im]

end TauCeti
