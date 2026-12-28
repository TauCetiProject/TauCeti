/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Topology.Homeomorph.Prod

/-!
# The closed unit disc and its upper half

The homeomorphism compresses each vertical segment of the closed unit disc onto its upper half.
It fixes the upper semicircle and sends the lower semicircle to the real diameter. These
boundary formulas give the two parts of the boundary needed when attaching discs along an edge.

## Main declarations

* `TauCeti.closedUnitDiscUpperHalfHomeomorph` maps the closed unit disc onto its closed upper half.
* `TauCeti.coe_closedUnitDiscUpperHalfHomeomorph_apply` gives its coordinate formula.
* `TauCeti.closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonneg` and
  `TauCeti.closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonpos` give the formulas on the
  upper and lower semicircles.

## References

The vertical rescaling and boundary formulas follow the PaperLib contributors' construction in
`PaperLib/Topology/SurfaceMappingClass/DiskPolygon.lean`, released under the Apache License 2.0.
[google-deepmind/formal-papers at commit `e40841e338ca701766205118b02a9f4339ceef94`](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/DiskPolygon.lean).
-/

public section

noncomputable section

namespace TauCeti

private theorem mem_closedUnitDisc_iff {z : ℂ} :
    z ∈ Metric.closedBall (0 : ℂ) 1 ↔
      z.re ^ 2 ≤ 1 ∧ -(√(1 - z.re ^ 2)) ≤ z.im ∧ z.im ≤ √(1 - z.re ^ 2) := by
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg z) zero_le_one, one_pow,
    ← sub_le_sub_iff_right (z.re ^ 2), Complex.sq_norm_sub_sq_re]
  constructor
  · intro him
    have hnonneg := (sq_nonneg z.im).trans him
    rw [← Real.sq_sqrt hnonneg] at him
    exact ⟨sub_nonneg.mp hnonneg, abs_le_of_sq_le_sq' him (Real.sqrt_nonneg _)⟩
  · rintro ⟨hre, hlo, hhi⟩
    simpa only [Real.sq_sqrt (sub_nonneg.mpr hre)] using sq_le_sq' hlo hhi

private def verticalCompression : ℂ ≃ₜ ℂ :=
  let coords := Complex.equivRealProdCLM.toHomeomorph
  let shear := Homeomorph.prodShear (Homeomorph.refl ℝ)
    (fun x ↦ (Equiv.subRight (√(1 - x ^ 2))).symm.trans (Equiv.divRight₀ 2 two_ne_zero))
    (by
      change Continuous fun p : ℝ × ℝ ↦ (p.2 + √(1 - p.1 ^ 2)) / 2
      fun_prop)
    (by
      change Continuous fun p : ℝ × ℝ ↦ p.2 * 2 - √(1 - p.1 ^ 2)
      fun_prop)
  (coords.trans shear).trans coords.symm

/-- The homeomorphism from the closed unit disc to its closed upper half that sends
`(x, y)` to `(x, (y + √(1 - x ^ 2)) / 2)`. -/
def closedUnitDiscUpperHalfHomeomorph :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im}) := by
  refine verticalCompression.subtype fun z ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_closedUnitDisc_iff]
  let h := √(1 - z.re ^ 2)
  change z.re ^ 2 ≤ 1 ∧ -h ≤ z.im ∧ z.im ≤ h ↔
    (z.re ^ 2 ≤ 1 ∧ -h ≤ (z.im + h) / 2 ∧ (z.im + h) / 2 ≤ h) ∧ 0 ≤ (z.im + h) / 2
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
  rfl

private theorem sqrt_one_sub_sq_re_eq_abs_im {z : ℂ} (hz : ‖z‖ = 1) :
    √(1 - z.re ^ 2) = |z.im| := by
  simpa only [hz, one_pow, Real.sqrt_sq_eq_abs] using
    congrArg Real.sqrt (Complex.sq_norm_sub_sq_re z)

/-- The homeomorphism fixes the upper semicircle pointwise. -/
theorem closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonneg {z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) (him : 0 ≤ (z : ℂ).im) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ) = (z : ℂ) := by
  rw [coe_closedUnitDiscUpperHalfHomeomorph_apply, sqrt_one_sub_sq_re_eq_abs_im hz,
    abs_of_nonneg him]
  exact Complex.ext rfl (add_self_div_two _)

/-- On the lower semicircle the homeomorphism gives the real coordinate on the diameter. -/
theorem closedUnitDiscUpperHalfHomeomorph_apply_of_im_nonpos {z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) (him : (z : ℂ).im ≤ 0) :
    (closedUnitDiscUpperHalfHomeomorph z : ℂ) = ((z : ℂ).re : ℂ) := by
  rw [coe_closedUnitDiscUpperHalfHomeomorph_apply, sqrt_one_sub_sq_re_eq_abs_im hz,
    abs_of_nonpos him]
  exact Complex.ext rfl (by simp)

end TauCeti
