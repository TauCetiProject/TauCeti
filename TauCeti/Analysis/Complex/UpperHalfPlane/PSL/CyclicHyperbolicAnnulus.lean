/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-!
# The round annulus coordinate of a cyclic dilation quotient

For `0 < L`, the dilation `z ↦ exp L * z` has translation length `L` by
`Matrix.ProjectiveSpecialLinearGroup.translationLength_dilation`. The principal logarithm
sends the upper half-plane to the strip `0 < im z < π` and turns the dilation into
translation by `L`. The width-`L` q-parameter on that strip, multiplied by
`R = exp (2 * π ^ 2 / L)`, identifies the orbit quotient with the annulus `1 < ‖w‖ < R`.

## Main declarations

* `TauCeti.UpperHalfPlane.dilationAnnulusCoordinate` is the holomorphic logarithmic coordinate.
* `TauCeti.UpperHalfPlane.range_dilationAnnulusCoordinate` finds its image.
* `TauCeti.UpperHalfPlane.dilationOrbitRel_iff_dilationAnnulusCoordinate_eq` identifies its fibres.
* `TauCeti.UpperHalfPlane.dilationQuotientAnnulusHomeomorph` identifies the quotient with the
  annulus.

The formula is inspired by the
[public cyclic annulus construction](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/CyclicHyperbolicAnnulus.lean#L59).
The public reference proves its image and fibre results using
[Wu Xiaobin's Li-Zhong-QC-formalization](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch08/S30_ModularGroupDiscontinuity.lean#L4110)
(Copyright 2026, Apache License 2.0).
-/

public section

noncomputable section

open Complex Function.Periodic Set Topology
open Matrix.SpecialLinearGroup (dilation)
open scoped Manifold MatrixGroups UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- The outer radius of the normalized annulus for the dilation with shift `L`. -/
def dilationAnnulusRadius (L : ℝ) : ℝ := Real.exp (2 * Real.pi ^ 2 / L)

theorem dilationAnnulusRadius_def (L : ℝ) :
    dilationAnnulusRadius L = Real.exp (2 * Real.pi ^ 2 / L) := by
  rw [dilationAnnulusRadius]

private theorem dilationAnnulusRadius_pos (L : ℝ) : 0 < dilationAnnulusRadius L :=
  Real.exp_pos _

/-- The logarithmic coordinate of the cyclic dilation quotient, with inner radius one. -/
def dilationAnnulusCoordinate (L : ℝ) (z : ℍ) : ℂ :=
  (dilationAnnulusRadius L : ℂ) * qParam L (Complex.log z)

theorem dilationAnnulusCoordinate_def (L : ℝ) (z : ℍ) :
    dilationAnnulusCoordinate L z =
      (Real.exp (2 * Real.pi ^ 2 / L) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * Complex.log z / L) := by
  rw [dilationAnnulusCoordinate, dilationAnnulusRadius_def, qParam]

/-- The logarithmic coordinate is holomorphic on the upper half-plane. -/
theorem mdifferentiable_dilationAnnulusCoordinate (L : ℝ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (dilationAnnulusCoordinate L) := by
  have hlog : MDiff (fun z : ℍ ↦ Complex.log (z : ℂ)) := fun z ↦
    (Complex.differentiableAt_log z.mem_slitPlane).mdifferentiableAt.comp z
      (_root_.UpperHalfPlane.mdifferentiable_coe z)
  exact mdifferentiable_const.mul (differentiable_qParam.mdifferentiable.comp hlog)

private theorem log_mem_strip (z : ℍ) :
    (Complex.log (z : ℂ)).im ∈ Ioo 0 Real.pi :=
  TauCeti.bijOn_log_upperHalfPlaneSet.mapsTo z.im_pos

private def logUpperHalfPlane (z : ℍ) : ℍ :=
  ⟨Complex.log z, (log_mem_strip z).1⟩

private theorem logUpperHalfPlane_injective : Function.Injective logUpperHalfPlane := by
  intro z z' h
  exact _root_.UpperHalfPlane.coe_injective <|
    TauCeti.bijOn_log_upperHalfPlaneSet.injOn z.im_pos z'.im_pos
      (congrArg _root_.UpperHalfPlane.coe h)

private theorem isOpenMap_logUpperHalfPlane : IsOpenMap logUpperHalfPlane := by
  apply _root_.UpperHalfPlane.isOpenEmbedding_coe.isOpenMap_iff.mpr
  intro U hU
  -- Forgetting the imaginary-part proof identifies the composite with the principal logarithm.
  change IsOpen ((fun z : ℍ ↦ Complex.log (z : ℂ)) '' U)
  rw [← image_image Complex.log _root_.UpperHalfPlane.coe U]
  exact Complex.expOpenPartialHomeomorph.symm.isOpen_image_of_subset_source
    (_root_.UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU)
    (by rintro _ ⟨z, -, rfl⟩; exact z.mem_slitPlane)

private theorem norm_rescaledQParam_mem_Ioo (L : ℝ) (hL : 0 < L) (u : ℍ) :
    ‖(dilationAnnulusRadius L : ℂ) * qParam L u‖ ∈ Ioo 1 (dilationAnnulusRadius L) ↔
      u.im < Real.pi := by
  have hR := dilationAnnulusRadius_pos L
  rw [mem_Ioo, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
    and_iff_left ((mul_lt_iff_lt_one_right hR).2 (norm_qParam_lt_one hL u.coe_im_pos))]
  rw [dilationAnnulusRadius, norm_qParam, ← Real.exp_add, Real.one_lt_exp_iff, ← add_div,
    div_pos_iff_of_pos_right hL]
  rw [show 2 * Real.pi ^ 2 + -2 * Real.pi * (u : ℂ).im =
    2 * Real.pi * (Real.pi - u.im) by
    rw [_root_.UpperHalfPlane.coe_im]
    ring]
  exact (mul_pos_iff_of_pos_left (mul_pos two_pos Real.pi_pos)).trans sub_pos

/-- The image of the logarithmic coordinate is the open annulus with radii `1` and
`dilationAnnulusRadius L`. -/
theorem range_dilationAnnulusCoordinate (L : ℝ) (hL : 0 < L) :
    range (dilationAnnulusCoordinate L) = {w : ℂ | ‖w‖ ∈ Ioo 1 (dilationAnnulusRadius L)} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact (norm_rescaledQParam_mem_Ioo L hL (logUpperHalfPlane z)).2 (log_mem_strip z).2
  · intro hw
    have hR := dilationAnnulusRadius_pos L
    have hR₀ := Complex.ofReal_ne_zero.2 hR.ne'
    have hq : ‖w / (dilationAnnulusRadius L : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
      exact hw.2
    obtain ⟨u, hu⟩ := (exists_qParam_eq_iff hL).2
      ⟨div_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hw.1)) hR₀, hq⟩
    have hwu : (dilationAnnulusRadius L : ℂ) * qParam L u = w := by
      rw [hu, mul_div_cancel₀ _ hR₀]
    have huπ := (norm_rescaledQParam_mem_Ioo L hL u).1 (hwu.symm ▸ hw)
    obtain ⟨z, hz, hzu⟩ := TauCeti.bijOn_log_upperHalfPlaneSet.surjOn
      (show (u : ℂ).im ∈ Ioo 0 Real.pi from ⟨u.im_pos, huπ⟩)
    exact ⟨⟨z, hz⟩, by
      -- The lift ⟨z, hz⟩ coerces to z, so hzu gives the logarithm in its coordinate.
      change (dilationAnnulusRadius L : ℂ) * qParam L (Complex.log z) = w
      rw [hzu, hwu]⟩

private theorem logUpperHalfPlane_dilation_zpow_smul (L : ℝ) (n : ℤ) (z : ℍ) :
    logUpperHalfPlane ((↑(dilation L) : PSL(2, ℝ)) ^ n • z) =
      ((n : ℝ) * L) +ᵥ logUpperHalfPlane z := by
  apply _root_.UpperHalfPlane.coe_injective
  rw [_root_.UpperHalfPlane.coe_vadd]
  -- The coerced values of logUpperHalfPlane are complex logarithms, so the logarithm of a
  -- positive real multiple applies.
  change Complex.log (((↑(dilation L) : PSL(2, ℝ)) ^ n • z : ℍ) : ℂ) =
    ((n : ℝ) * L : ℝ) + Complex.log (z : ℂ)
  rw [← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow,
    _root_.UpperHalfPlane.pslMk_smul, coe_dilation_smul, Complex.log_ofReal_mul (Real.exp_pos _)
      z.ne_zero, Real.log_exp]

/-- The orbit quotient of the upper half-plane by the dilation `z ↦ exp L * z`. -/
abbrev DilationQuotient (L : ℝ) :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers (↑(dilation L) : PSL(2, ℝ))) ℍ

/-- Two points have the same logarithmic coordinate exactly when they are in the same orbit of
the cyclic dilation group. -/
theorem dilationOrbitRel_iff_dilationAnnulusCoordinate_eq (L : ℝ) (hL : 0 < L) (z z' : ℍ) :
    MulAction.orbitRel (Subgroup.zpowers (↑(dilation L) : PSL(2, ℝ))) ℍ z z' ↔
      dilationAnnulusCoordinate L z = dilationAnnulusCoordinate L z' := by
  have hq :
      (dilationAnnulusCoordinate L z = dilationAnnulusCoordinate L z') ↔
        qParamPuncturedUnitDisc L hL (logUpperHalfPlane z) =
          qParamPuncturedUnitDisc L hL (logUpperHalfPlane z') := by
    -- Coercing logUpperHalfPlane to ℂ recovers the logarithm in each coordinate. This
    -- exposes the common radius factor and the complex values of the q-parameters.
    change (dilationAnnulusRadius L : ℂ) * qParam L (logUpperHalfPlane z) =
      (dilationAnnulusRadius L : ℂ) * qParam L (logUpperHalfPlane z') ↔ _
    rw [mul_right_inj' (Complex.ofReal_ne_zero.2 (dilationAnnulusRadius_pos L).ne'),
      ← coe_qParamPuncturedUnitDisc L hL, ← coe_qParamPuncturedUnitDisc L hL]
    exact TauCeti.Complex.UnitDisc.isOpenEmbedding_coe_punctured.injective.eq_iff
  rw [hq, qParamPuncturedUnitDisc_eq_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, hgz⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨n, (congrArg logUpperHalfPlane hgz).symm.trans
      (logUpperHalfPlane_dilation_zpow_smul L n z')⟩
  · rintro ⟨n, hn⟩
    refine ⟨⟨_, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, logUpperHalfPlane_injective ?_⟩
    exact (logUpperHalfPlane_dilation_zpow_smul L n z').trans hn.symm

/-- The logarithmic coordinate is an open map to the complex plane. -/
theorem isOpenMap_dilationAnnulusCoordinate (L : ℝ) (hL : 0 < L) :
    IsOpenMap (dilationAnnulusCoordinate L) := by
  have hR := Complex.ofReal_ne_zero.2 (dilationAnnulusRadius_pos L).ne'
  have hq := (isOpenQuotientMap_qParamPuncturedUnitDisc L hL).isOpenMap
  unfold dilationAnnulusCoordinate
  simpa only [Function.comp_def, Homeomorph.coe_mulLeft₀, coe_qParamPuncturedUnitDisc,
    logUpperHalfPlane, _root_.UpperHalfPlane.coe_mk] using
    (Homeomorph.mulLeft₀ _ hR).isOpenMap.comp
      (TauCeti.Complex.UnitDisc.isOpenEmbedding_coe_punctured.isOpenMap.comp
        (hq.comp isOpenMap_logUpperHalfPlane))

/-- The logarithmic coordinate identifies the cyclic dilation quotient with the round annulus. -/
def dilationQuotientAnnulusHomeomorph (L : ℝ) (hL : 0 < L) :
    DilationQuotient L ≃ₜ {w : ℂ // ‖w‖ ∈ Ioo 1 (dilationAnnulusRadius L)} :=
  (Homeomorph.Quotient.congrRight (dilationOrbitRel_iff_dilationAnnulusCoordinate_eq L hL)).trans <|
    (Homeomorph.quotientKerEquivRange ((isOpenMap_dilationAnnulusCoordinate L hL).isStrictMap
      (mdifferentiable_dilationAnnulusCoordinate L).continuous)).trans <|
      Homeomorph.setCongr (range_dilationAnnulusCoordinate L hL)

@[simp]
theorem coe_dilationQuotientAnnulusHomeomorph_mk (L : ℝ) (hL : 0 < L) (z : ℍ) :
    (dilationQuotientAnnulusHomeomorph L hL (Quotient.mk'' z) : ℂ) =
      dilationAnnulusCoordinate L z := by
  rw [dilationQuotientAnnulusHomeomorph]
  rfl

end TauCeti.UpperHalfPlane
