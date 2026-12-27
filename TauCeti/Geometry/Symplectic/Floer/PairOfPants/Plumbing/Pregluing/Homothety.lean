/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.HeightCutoff
public import TauCeti.Analysis.Sobolev.Conformal.Homothety
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Metric

/-!
# The two charts of the plumbed sphere as cut-off homotheties

The plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `L` is covered by two pairs of pants: the
receiving one, included by the identity, and the inserted one, included by the plumbing map `ψ`. In
real coordinates the inverse of `ψ` is a homothety `z ↦ b z + d`. This file shows that both charts,
cut off along the neck, are cut-off homotheties for the cylindrical metrics in the sense of
`TauCeti.ConformalSobolev.IsCutHomothety`, with constants which do not depend on the neck length.
Sections and right inverses are transferred along them between the plumbed sphere and the two pairs
of pants.

The cutoffs are functions of the height `Re ζ_q` of the end `q`, extended by a constant over the
center `c_q` (`TauCeti.ThricePuncturedSphere.Puncture.endHeightCutoff`). Since the metric of the
plumbed sphere dominates `|dz| / |z - c_q|`, the derivative of such a cutoff in this metric is at
most the slope of its profile, up to a universal constant.

## Main results

* `TauCeti.Floer.norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight`: the derivative of a
  cutoff in the height, in the metric of a sphere with moving input ends one of which is at `c_q`.
* `TauCeti.Floer.isCutHomothety_endHeightCutoff_zero`,
  `TauCeti.Floer.isCutHomothety_endHeightCutoff_one`: the identity and the inverse plumbing map, cut
  off in the height, are cut-off homotheties onto the pair of pants with constants `1` and `3`.
-/

public section

open Filter Set Function Topology Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)

namespace TauCeti

namespace Floer

variable {q r : Puncture}

variable {χ : ℝ → ℝ} {c : ℝ}

/-- **The derivative of a cutoff in the height, in the metric of a sphere with moving input ends.**
If one of the centers of the input ends is `c_q`, the derivative is at most the slope `D` of the
profile times a constant which does not depend on the centers. -/
theorem norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight {ι : Type*} [Fintype ι]
    (hχ : Differentiable ℝ χ) {D : ℝ} (hD : ∀ s, |deriv χ s| ≤ D) (a : ι → ℂ) (i : ι)
    (hi : a i = q.endCenter) {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ‖fderiv ℝ (endHeightCutoff q χ c) z‖ ≤
      D * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * √(movingEndsWeight a z) := by
  have h := inv_sqrt_movingEndsWeight_le_norm_sub (c := a) i (z := z) (by rwa [hi])
  rw [hi] at h
  rw [← div_le_iff₀ (Real.sqrt_pos.2 (movingEndsWeight_pos a z)), div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    (norm_fderiv_endHeightCutoff_mul_norm_sub_le hχ hD z)

/-- **The receiving chart of the plumbed sphere, cut off.** Let the profile `χ` take values in
`[-1, 1]`, vanish above a height `a ≤ L` and have a small slope. Then the identity, cut off by `χ`
in the height of the end `q`, is a cut-off homothety from the plumbed sphere of neck length `L` onto
the pair of pants, with constants `1` and `3`. -/
theorem isCutHomothety_endHeightCutoff_zero (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    {L a : ℝ} (ha : a ≤ L) (hχ : ContDiff ℝ 2 χ) (hχ₁ : ∀ s, |χ s| ≤ 1)
    (hχ₀ : ∀ s, a < s → χ s = 0) {D : ℝ} (hD : ∀ s, |deriv χ s| ≤ D)
    (hD₁ : D * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 1) :
    ConformalSobolev.IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap L 1, r.endCenter] i}
      (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter]) thricePuncturedSphereReal
      cylindricalWeight 1 0 (endHeightCutoff q χ 0) 1 3 := by
  have hU := setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr L
  rw [plumbedCenters_def] at hU
  have hc : ∀ᶠ s in atTop, χ s = 0 := (eventually_gt_atTop a).mono hχ₀
  have hS (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] i) : z ∈ thricePuncturedSphereReal :=
    mem_thricePuncturedSphereReal_iff.2 (hU.subset hz).1
  refine ⟨isWeight_movingEndsWeight _, isWeight_cylindricalWeight, one_ne_zero,
    contDiff_endHeightCutoff hχ hc, fun z _ ↦ abs_endHeightCutoff_le_one hχ₁ (by simp) z,
    fun z hz ↦ ?_, fun z hz ↦ ?_, by norm_num, fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · exact (norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight
      (hχ.differentiable two_ne_zero) hD ![q.endCenter, q.plumbingMap L 1, r.endCenter] 0 rfl
        (by simpa using hz 0)).trans
        (mul_le_mul_of_nonneg_right hD₁ (Real.sqrt_nonneg _))
  · -- The point `ψ(1)` lies beyond the height `L`.
    obtain ⟨-, h₂⟩ := ne_and_le_of_mem_tsupport_endHeightCutoff_zero hχ₀ hz
    rw [one_smul, add_zero, hU, mem_thricePuncturedSphereReal_iff]
    refine ⟨fun h ↦ ⟨h, fun h' ↦ ?_⟩, fun h ↦ h.1⟩
    rw [h', re_endCoord_plumbingMap q L one_ne_zero] at h₂
    linarith [re_endCoord_inf_one_pos]
  · rw [one_smul, add_zero]
    have := cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr L z
    have := movingEndsWeight_plumbingMap_le_mul_cylindricalWeight (L := L) hq hrq hr (hS z hz.1) (by
      rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]
      exact (ne_and_le_of_mem_tsupport_endHeightCutoff_zero hχ₀ hz.2).2.trans ha)
    linarith [cylindricalWeight_nonneg z]
  · rw [one_smul, add_zero]
    have := cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr L z
    linarith [cylindricalWeight_nonneg z]

/-- **The inserted chart of the plumbed sphere, cut off.** Let the profile `χ` take values in
`[-1, 1]`, vanish below a height `a > 0`, be `1` at large heights and have a small slope. Then the
inverse plumbing map of neck length `L`, cut off by `χ` in the height of the end `q`, is a cut-off
homothety from the plumbed sphere onto the pair of pants, with constants `1` and `3`. -/
theorem isCutHomothety_endHeightCutoff_one (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    {L a : ℝ} (ha : 0 < a) (hχ : ContDiff ℝ 2 χ) (hχ₁ : ∀ s, |χ s| ≤ 1)
    (hχ₀ : ∀ s, s < a → χ s = 0) (hc : ∀ᶠ s in atTop, χ s = 1) {D : ℝ}
    (hD : ∀ s, |deriv χ s| ≤ D)
    (hD₁ : D * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 1) :
    ConformalSobolev.IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap L 1, r.endCenter] i}
      (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter]) thricePuncturedSphereReal
      cylindricalWeight (q.plumbingFactor L).re⁻¹
      (-((q.plumbingFactor L).re⁻¹ • Complex.equivRealProdCLM q.endCenter))
      (endHeightCutoff q χ 1) 1 3 := by
  have hf : 0 < ‖q.plumbingFactor L‖ ^ 2 := pow_pos (norm_pos_iff.2 (q.plumbingFactor_ne_zero L)) 2
  have hb : (q.plumbingFactor L).re⁻¹ ^ 2 = (‖q.plumbingFactor L‖ ^ 2)⁻¹ := by
    rw [← abs_re_plumbingFactor, sq_abs, inv_pow]
  refine ⟨isWeight_movingEndsWeight _, isWeight_cylindricalWeight,
    inv_ne_zero (q.re_plumbingFactor_ne_zero L), contDiff_endHeightCutoff hχ hc,
    fun z _ ↦ abs_endHeightCutoff_le_one hχ₁ (by simp) z, fun z hz ↦ ?_, fun z hz ↦ ?_,
    by norm_num, fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · exact (norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight
      (hχ.differentiable two_ne_zero) hD ![q.endCenter, q.plumbingMap L 1, r.endCenter] 0 rfl
        (by simpa using hz 0)).trans
        (mul_le_mul_of_nonneg_right hD₁ (Real.sqrt_nonneg _))
  · -- The other input `c_r` lies below the height `0`.
    have h := eq_or_le_of_mem_tsupport_endHeightCutoff hχ₀ hz
    have hrz : Complex.equivRealProdCLM.symm z ≠ r.endCenter := fun h' ↦ by
      rw [h'] at h
      have hn := norm_endCenter_sub_endCenter hr hq hrq.symm
      rcases h with h | h
      · rw [h, sub_self, norm_zero] at hn
        exact zero_ne_one hn
      · linarith [re_endCoord_nonpos_of_le_norm_sub_endCenter hq (w := r.endCenter)
          (by rw [hn]; norm_num)]
    rw [inv_re_plumbingFactor_smul_add, mem_thricePuncturedSphereReal_iff,
      equivRealProdCLM_symm_realChart, Ne, Ne, sub_endCenter_div_plumbingFactor_eq_one_iff,
      div_eq_zero_iff, sub_eq_zero]
    simp [Fin.forall_fin_succ, q.plumbingFactor_ne_zero L, hrz]
  · rw [inv_re_plumbingFactor_smul_add, hb]
    have h : 0 < (q.endCoord (Complex.equivRealProdCLM.symm z)).re :=
      ha.trans_le ((eq_or_le_of_mem_tsupport_endHeightCutoff hχ₀ hz.2).resolve_left
        (by simpa using hz.1 0))
    have h₁ := movingEndsWeight_le_mul_cylindricalWeight_realChart_sub_endCenter_div hq hrq hr L
      (by simpa using hz.1 0) (by rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]; exact h.le)
    have h₂ := movingEndsWeight_nonneg ![q.endCenter, q.plumbingMap L 1, r.endCenter] z
    linarith
  · rw [inv_re_plumbingFactor_smul_add, hb, ← div_eq_inv_mul, div_le_iff₀ hf]
    have h := cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight q L r z
    have h₀ := mul_nonneg hf.le (movingEndsWeight_nonneg
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] z)
    linarith

end Floer

end TauCeti
