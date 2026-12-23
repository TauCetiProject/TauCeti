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
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The round annulus coordinate of a cyclic dilation quotient

For `0 < L`, the dilation `z ↦ exp L * z` has translation length `L` by
`Matrix.ProjectiveSpecialLinearGroup.translationLength_dilation`. The principal logarithm
sends the upper half-plane to the strip `0 < im z < π` and turns the dilation into
translation by `L`. The width-`L` q-parameter on that strip, multiplied by
`R = exp (2 * π ^ 2 / L)`, identifies the orbit quotient with the annulus `1 < ‖w‖ < R`.

## Main declarations

* `TauCeti.UpperHalfPlane.dilationAnnulusCoordinate` is the holomorphic logarithmic coordinate.
* `TauCeti.UpperHalfPlane.norm_dilationAnnulusCoordinate` and
  `TauCeti.UpperHalfPlane.phase_dilationAnnulusCoordinate` give its modulus and unit phase.
* `TauCeti.UpperHalfPlane.dilationAnnulusCoordinate_zpow_smul` gives invariance under integer
  powers of the dilation.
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

/-- The normalizing factor, which is the outer radius of the annulus for `0 < L`. -/
def dilationAnnulusRadius (L : ℝ) : ℝ := Real.exp (2 * Real.pi ^ 2 / L)

theorem dilationAnnulusRadius_def (L : ℝ) :
    dilationAnnulusRadius L = Real.exp (2 * Real.pi ^ 2 / L) := by
  rw [dilationAnnulusRadius]

/-- The normalizing factor is positive for every real shift. -/
@[simp]
theorem dilationAnnulusRadius_pos (L : ℝ) : 0 < dilationAnnulusRadius L := by
  rw [dilationAnnulusRadius_def]
  exact Real.exp_pos _

/-- For positive shift, the outer radius exceeds the inner radius one. -/
theorem one_lt_dilationAnnulusRadius {L : ℝ} (hL : 0 < L) : 1 < dilationAnnulusRadius L := by
  rw [dilationAnnulusRadius_def, Real.one_lt_exp_iff]
  exact div_pos (mul_pos two_pos (pow_pos Real.pi_pos _)) hL

/-- The logarithmic coordinate of the cyclic dilation quotient, with inner radius one for
positive `L`. -/
def dilationAnnulusCoordinate (L : ℝ) (z : ℍ) : ℂ :=
  (dilationAnnulusRadius L : ℂ) * qParam L (Complex.log z)

theorem dilationAnnulusCoordinate_def (L : ℝ) (z : ℍ) :
    dilationAnnulusCoordinate L z =
      (Real.exp (2 * Real.pi ^ 2 / L) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * Complex.log z / L) := by
  rw [dilationAnnulusCoordinate, dilationAnnulusRadius_def, qParam]

private theorem dilationAnnulusCoordinate_eq_mul_qParam (L : ℝ) :
    dilationAnnulusCoordinate L =
      fun z ↦ (dilationAnnulusRadius L : ℂ) * qParam L (logUpperHalfPlane z) := by
  funext z
  rw [dilationAnnulusCoordinate, coe_logUpperHalfPlane]

private theorem norm_rescaledQParam (L : ℝ) (u : ℂ) :
    ‖(dilationAnnulusRadius L : ℂ) * qParam L u‖ =
      Real.exp (2 * Real.pi * (Real.pi - u.im) / L) := by
  rw [norm_mul, Complex.norm_of_nonneg (dilationAnnulusRadius_pos L).le,
    dilationAnnulusRadius_def, norm_qParam, ← Real.exp_add, ← add_div]
  congr 1
  ring

/-- The modulus of the logarithmic coordinate depends only on the argument of `z`. -/
theorem norm_dilationAnnulusCoordinate (L : ℝ) (z : ℍ) :
    ‖dilationAnnulusCoordinate L z‖ = Real.exp (2 * Real.pi * (Real.pi - Complex.arg z) / L) := by
  rw [dilationAnnulusCoordinate_eq_mul_qParam, norm_rescaledQParam, coe_logUpperHalfPlane,
    Complex.log_im]

/-- The unit phase of the logarithmic coordinate is the exponential of `2πi log ‖z‖ / L`. -/
theorem phase_dilationAnnulusCoordinate (L : ℝ) (z : ℍ) :
    dilationAnnulusCoordinate L z / ‖dilationAnnulusCoordinate L z‖ =
      Complex.exp (2 * Real.pi * Complex.I * (Real.log ‖(z : ℂ)‖ / L : ℝ)) := by
  let w : ℂ := (2 * Real.pi ^ 2 / L : ℝ) + (2 * Real.pi : ℝ) * (I * Complex.log z) / L
  have hw : dilationAnnulusCoordinate L z = Complex.exp w := by
    rw [dilationAnnulusCoordinate_def, Complex.ofReal_exp, ← Complex.exp_add]
    simp only [w, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  have him : w.im = 2 * Real.pi * Real.log ‖(z : ℂ)‖ / L := by
    simp only [w, Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_ofReal_im,
      Complex.im_ofReal_mul, Complex.I_mul_im, Complex.log_re]
  rw [hw, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  calc
    w - (w.re : ℂ) = (w.im : ℂ) * I := by
      rw [sub_eq_iff_eq_add, add_comm, Complex.re_add_im]
    _ = _ := by
      rw [him, mul_div_assoc, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact mul_right_comm _ _ _

/-- The logarithmic coordinate is holomorphic on the upper half-plane. -/
theorem mdifferentiable_dilationAnnulusCoordinate (L : ℝ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (dilationAnnulusCoordinate L) := by
  have hlog : MDiff (fun z : ℍ ↦ Complex.log (z : ℂ)) := fun z ↦
    (Complex.differentiableAt_log z.mem_slitPlane).mdifferentiableAt.comp z
      (_root_.UpperHalfPlane.mdifferentiable_coe z)
  simpa only [dilationAnnulusCoordinate_eq_mul_qParam, coe_logUpperHalfPlane, Pi.mul_def,
    Function.comp_def] using
    mdifferentiable_const.mul (differentiable_qParam.mdifferentiable.comp hlog)

private theorem norm_rescaledQParam_mem_Ioo (L : ℝ) (hL : 0 < L) (u : ℍ) :
    ‖(dilationAnnulusRadius L : ℂ) * qParam L u‖ ∈ Ioo 1 (dilationAnnulusRadius L) ↔
      u.im < Real.pi := by
  have hR := dilationAnnulusRadius_pos L
  have hu : ‖(dilationAnnulusRadius L : ℂ) * qParam L u‖ < dilationAnnulusRadius L := by
    rw [norm_mul, Complex.norm_of_nonneg hR.le, mul_lt_iff_lt_one_right hR]
    exact norm_qParam_lt_one hL u.coe_im_pos
  rw [mem_Ioo, and_iff_left hu, norm_rescaledQParam, Real.one_lt_exp_iff,
    div_pos_iff_of_pos_right hL, _root_.UpperHalfPlane.coe_im]
  exact (mul_pos_iff_of_pos_left (mul_pos two_pos Real.pi_pos)).trans sub_pos

/-- The image of the logarithmic coordinate is the open annulus with radii `1` and
`dilationAnnulusRadius L`. -/
theorem range_dilationAnnulusCoordinate (L : ℝ) (hL : 0 < L) :
    range (dilationAnnulusCoordinate L) = {w : ℂ | ‖w‖ ∈ Ioo 1 (dilationAnnulusRadius L)} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    rw [mem_ofPred_eq, dilationAnnulusCoordinate_eq_mul_qParam]
    apply (norm_rescaledQParam_mem_Ioo L hL (logUpperHalfPlane z)).2
    rw [← _root_.UpperHalfPlane.coe_im, coe_logUpperHalfPlane]
    exact (log_mem_strip z).2
  · intro hw
    have hR := dilationAnnulusRadius_pos L
    have hR₀ := Complex.ofReal_ne_zero.2 hR.ne'
    have hq : ‖w / (dilationAnnulusRadius L : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_of_nonneg hR.le, div_lt_one hR]
      exact hw.2
    obtain ⟨u, hu⟩ := (exists_qParam_eq_iff hL).2
      ⟨div_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hw.1)) hR₀, hq⟩
    have hwu : (dilationAnnulusRadius L : ℂ) * qParam L u = w := by
      rw [hu, mul_div_cancel₀ _ hR₀]
    have huπ := (norm_rescaledQParam_mem_Ioo L hL u).1 (hwu.symm ▸ hw)
    obtain ⟨z, hz, hzu⟩ := TauCeti.bijOn_log_upperHalfPlaneSet.surjOn
      (show (u : ℂ).im ∈ Ioo 0 Real.pi from ⟨u.im_pos, huπ⟩)
    exact ⟨⟨z, hz⟩, by
      simp only [dilationAnnulusCoordinate_eq_mul_qParam, coe_logUpperHalfPlane, hzu, hwu]⟩

private theorem logUpperHalfPlane_dilation_zpow_smul (L : ℝ) (n : ℤ) (z : ℍ) :
    logUpperHalfPlane ((↑(dilation L) : PSL(2, ℝ)) ^ n • z) =
      ((n : ℝ) * L) +ᵥ logUpperHalfPlane z := by
  apply _root_.UpperHalfPlane.coe_injective
  rw [_root_.UpperHalfPlane.coe_vadd, coe_logUpperHalfPlane, coe_logUpperHalfPlane,
    ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow,
    _root_.UpperHalfPlane.pslMk_smul, coe_dilation_smul,
    Complex.log_ofReal_mul (Real.exp_pos _) z.ne_zero, Real.log_exp]

/-- Every integer power of the dilation preserves the logarithmic coordinate. -/
@[simp↓]
theorem dilationAnnulusCoordinate_zpow_smul (L : ℝ) (n : ℤ) (z : ℍ) :
    dilationAnnulusCoordinate L ((↑(dilation L) : PSL(2, ℝ)) ^ n • z) =
      dilationAnnulusCoordinate L z := by
  simp only [dilationAnnulusCoordinate_eq_mul_qParam, logUpperHalfPlane_dilation_zpow_smul,
    _root_.UpperHalfPlane.coe_vadd, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [add_comm ((n : ℂ) * L), (TauCeti.Periodic.periodic_qParam L).int_mul n _]

/-- The dilation generator preserves the logarithmic coordinate. -/
@[simp↓]
theorem dilationAnnulusCoordinate_dilation_smul (L : ℝ) (z : ℍ) :
    dilationAnnulusCoordinate L ((↑(dilation L) : PSL(2, ℝ)) • z) =
      dilationAnnulusCoordinate L z := by
  simpa only [zpow_one] using dilationAnnulusCoordinate_zpow_smul L 1 z

/-- The orbit quotient of the upper half-plane by the dilation `z ↦ exp L * z`. -/
abbrev DilationQuotient (L : ℝ) :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers (↑(dilation L) : PSL(2, ℝ))) ℍ

/-- Two points have the same logarithmic coordinate exactly when they are in the same orbit of
the cyclic dilation group. -/
theorem dilationOrbitRel_iff_dilationAnnulusCoordinate_eq (L : ℝ) (hL : 0 < L) (z z' : ℍ) :
    MulAction.orbitRel (Subgroup.zpowers (↑(dilation L) : PSL(2, ℝ))) ℍ z z' ↔
      dilationAnnulusCoordinate L z = dilationAnnulusCoordinate L z' := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact dilationAnnulusCoordinate_zpow_smul L n z'
  · rw [dilationAnnulusCoordinate_eq_mul_qParam,
      mul_right_inj' (Complex.ofReal_ne_zero.2 (dilationAnnulusRadius_pos L).ne'),
      ← coe_qParamPuncturedUnitDisc L hL, ← coe_qParamPuncturedUnitDisc L hL,
      TauCeti.Complex.UnitDisc.isOpenEmbedding_coe_punctured.injective.eq_iff,
      qParamPuncturedUnitDisc_eq_iff]
    rintro ⟨n, hn⟩
    refine ⟨⟨_, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, logUpperHalfPlane_injective ?_⟩
    exact (logUpperHalfPlane_dilation_zpow_smul L n z').trans hn.symm

/-- The logarithmic coordinate is an open map to the complex plane. -/
theorem isOpenMap_dilationAnnulusCoordinate (L : ℝ) (hL : 0 < L) :
    IsOpenMap (dilationAnnulusCoordinate L) := by
  have hR := Complex.ofReal_ne_zero.2 (dilationAnnulusRadius_pos L).ne'
  have hq := (isOpenQuotientMap_qParamPuncturedUnitDisc L hL).isOpenMap
  simpa only [dilationAnnulusCoordinate_eq_mul_qParam, Function.comp_def, Homeomorph.coe_mulLeft₀,
    coe_qParamPuncturedUnitDisc] using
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

private theorem quotientKerEquivRange_apply_mk {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsStrictMap f) (x : X) :
    Homeomorph.quotientKerEquivRange hf (Quotient.mk (Setoid.ker f) x) = ⟨f x, x, rfl⟩ := by
  -- The forward map lifts `f` to its kernel quotient and restricts its codomain to the range.
  rfl

/-- The quotient homeomorphism evaluates on a representative as the logarithmic coordinate. -/
@[simp]
theorem coe_dilationQuotientAnnulusHomeomorph_mk (L : ℝ) (hL : 0 < L) (z : ℍ) :
    (dilationQuotientAnnulusHomeomorph L hL (Quotient.mk'' z) : ℂ) =
      dilationAnnulusCoordinate L z := by
  simp only [dilationQuotientAnnulusHomeomorph, Homeomorph.trans_apply,
    Homeomorph.Quotient.congrRight_mk, quotientKerEquivRange_apply_mk]
  exact congrArg Subtype.val
    (Homeomorph.setCongr_apply (range_dilationAnnulusCoordinate L hL)
      ⟨dilationAnnulusCoordinate L z, z, rfl⟩)

end TauCeti.UpperHalfPlane
