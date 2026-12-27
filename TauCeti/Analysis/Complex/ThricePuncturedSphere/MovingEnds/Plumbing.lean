/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing

/-!
# The truncations of a plumbed sphere

Plumb the output end of a thrice-punctured sphere `S'` into the input end `q` of another one, `S`,
along a neck of length `L`, through the plumbing map `ψ`
(`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`). The plumbed sphere is a sphere with
three moving input ends, whose centers and scales are
`TauCeti.ThricePuncturedSphere.Puncture.plumbedCenters q r L` and
`TauCeti.ThricePuncturedSphere.Puncture.plumbedScales q r L`, so it has the truncations `Σ_R` of
`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`. The middle circle of the neck cuts it
into a part of `S` and the image under `ψ` of a part of `S'`
(`TauCeti.ThricePuncturedSphere.Puncture.plumbedSphere_eq_union`), and this file shows that it cuts
`Σ_R` into the corresponding parts of the truncations `S_R` and `S'_R`, once `R ≥ L / 2`
(`TauCeti.ThricePuncturedSphere.Puncture.preimage_puncturedSphereTruncation_plumbed`). Integrals
over the truncations of the plumbed sphere are computed on the two thrice-punctured spheres in this
way.
-/

public section

open Set Real
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)

namespace TauCeti.ThricePuncturedSphere.Puncture

variable {q r : Puncture} {L R : ℝ}

/-- Membership in the truncation of the thrice-punctured sphere through the two input centers in
either order. -/
private theorem mem_truncation_iff_of_ne (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {w : ℂ} :
    w ∈ truncation R ↔ Real.exp (-(2 * π * R)) / 2 ≤ ‖w - q.endCenter‖ ∧
      Real.exp (-(2 * π * R)) / 2 ≤ ‖w - r.endCenter‖ ∧ ‖w‖ ≤ 2 * Real.exp (2 * π * R) := by
  rw [truncation_eq]
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff, endCenter_zero,
      endCenter_one, sub_zero] <;> tauto

/-- The side of the middle circle on the receiving sphere. -/
private theorem endSign_mul_re_endCoord_le_half_iff (hq : q ≠ inf) {w : ℂ}
    (hw : w ∈ truncation R) : q.endSign * (q.endCoord w).re ≤ L / 2 ↔
      Real.exp (-(π * L)) / 2 ≤ ‖w - q.endCenter‖ := by
  rw [endSign_eq_one hq, one_mul,
    re_endCoord_le_iff hq (ne_endCenter ((mem_truncation.1 hw).imp_right And.left) q)]
  ring_nf

/-- The side of the middle circle on the inserted sphere. -/
private theorem endSign_inf_mul_re_endCoord_le_half_iff {w : ℂ} (hw : w ∈ truncation R) :
    inf.endSign * (inf.endCoord w).re ≤ L / 2 ↔ ‖w‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹ := by
  have h := norm_cylindricalEndLift_sub_endCenter inf (inf.endCoord w)
  rw [cylindricalEndLift_endCoord inf
    (ne_endCenter ((mem_truncation.1 hw).imp_right And.left) inf), endCenter_inf, sub_zero] at h
  have h2 : inf.endRadius (-(L / 2)) = 2 * (Real.exp (-(π * L)))⁻¹ := by
    rw [endRadius_def, endScale_inf, Complex.norm_ofNat, ← Real.exp_neg]
    ring_nf
  rw [h, ← h2, endRadius_le_endRadius_iff, endSign_inf]
  constructor <;> intro h <;> linarith

/-- Membership in the truncation of the plumbed sphere, with twice the radius `m = exp (-πL)` of the
middle circle. -/
private theorem mem_puncturedSphereTruncation_plumbed_iff (hq : q ≠ inf) (hr : r ≠ inf) {w : ℂ} :
    w ∈ puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R ↔
      Real.exp (-(π * L)) ^ 2 / 4 * Real.exp (-(2 * π * R)) / 2 ≤ ‖w - q.endCenter‖ ∧
      Real.exp (-(π * L)) ^ 2 / 4 * Real.exp (-(2 * π * R)) / 2 ≤ ‖w - q.plumbingMap L 1‖ ∧
        Real.exp (-(2 * π * R)) / 2 ≤ ‖w - r.endCenter‖ ∧ ‖w‖ ≤ 2 * Real.exp (2 * π * R) := by
  have h2 : ‖2 * r.endScale‖ = 1 := by
    rw [norm_mul, norm_endScale hr]
    norm_num
  simp only [mem_puncturedSphereTruncation, Fin.forall_fin_succ, plumbedCenters_def,
    plumbedScales_def, Matrix.cons_val_zero, Matrix.cons_val_succ, norm_neg,
    norm_plumbingFactor_eq_sq_div_of_ne_inf hq, show 2 * π * (L / 2) = π * L by ring, h2,
    one_mul, IsEmpty.forall_iff, and_true, and_assoc]

/-- The plumbing map scales distances by `m² / 4`, for twice the radius `m = exp (-πL)` of the
middle circle. -/
private theorem norm_plumbingMap_sub_plumbingMap (hq : q ≠ inf) (v v' : ℂ) :
    ‖q.plumbingMap L v - q.plumbingMap L v'‖ = Real.exp (-(π * L)) ^ 2 / 4 * ‖v - v'‖ := by
  rw [plumbingMap_apply, plumbingMap_apply, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
    norm_plumbingFactor_eq_sq_div_of_ne_inf hq, show 2 * π * (L / 2) = π * L by ring]

/-- The part of the receiving sphere lies in the truncation of the plumbed sphere. -/
private theorem mem_puncturedSphereTruncation_plumbed_of_le (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) (hL : 0 ≤ L) (hR : L / 2 ≤ R) {w : ℂ} (hw : w ∈ truncation R)
    (h : Real.exp (-(π * L)) / 2 ≤ ‖w - q.endCenter‖) :
    w ∈ puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R := by
  obtain ⟨-, h₂, h₃⟩ := (mem_truncation_iff_of_ne hq hrq hr).1 hw
  refine (mem_puncturedSphereTruncation_plumbed_iff hq hr).2 ⟨?_, ?_, h₂, h₃⟩
  all_goals
    have hm₀ : 0 < Real.exp (-(π * L)) := Real.exp_pos _
    have hm₁ : Real.exp (-(π * L)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have he₁ : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have hmm : Real.exp (-(π * L)) ^ 2 ≤ Real.exp (-(π * L)) := by nlinarith
    have hsmall : Real.exp (-(π * L)) ^ 2 / 4 * Real.exp (-(2 * π * R)) / 2 ≤
        Real.exp (-(π * L)) ^ 2 / 8 := by nlinarith [sq_nonneg (Real.exp (-(π * L)))]
  · linarith
  · have h1 := norm_plumbingMap_sub_plumbingMap (L := L) hq 1 0
    rw [plumbingMap_zero, sub_zero, norm_one, mul_one] at h1
    have := norm_sub_le_norm_sub_add_norm_sub w (q.plumbingMap L 1) q.endCenter
    linarith

/-- The image of the part of the inserted sphere lies in the truncation of the plumbed sphere. -/
private theorem plumbingMap_mem_puncturedSphereTruncation_plumbed (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) (hL : 0 ≤ L) (hR : L / 2 ≤ R) {v : ℂ} (hv : v ∈ truncation R)
    (h : ‖v‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹) : q.plumbingMap L v ∈
      puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R := by
  obtain ⟨h₀, h₁, -⟩ := (mem_truncation_iff_of_ne (q := zero) (r := one) (by decide) (by decide)
    (by decide)).1 hv
  rw [endCenter_zero, sub_zero] at h₀
  rw [endCenter_one] at h₁
  have hm₁ : Real.exp (-(π * L)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have he₁ : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hE₁ : 1 ≤ Real.exp (2 * π * R) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hψ := norm_plumbingMap_sub_plumbingMap (L := L) hq v 0
  rw [plumbingMap_zero, sub_zero] at hψ
  -- The image lies in the disc of the middle circle.
  have hle : Real.exp (-(π * L)) ^ 2 / 4 * ‖v‖ ≤ Real.exp (-(π * L)) / 2 := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
    ring
  have hqr : ‖q.endCenter - r.endCenter‖ = 1 ∧ ‖q.endCenter‖ ≤ 1 := by
    rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hc := norm_sub_le_norm_sub_add_norm_sub q.endCenter (q.plumbingMap L v) r.endCenter
  rw [norm_sub_rev q.endCenter (q.plumbingMap L v), hψ, hqr.1] at hc
  have hn := norm_add_le (q.plumbingMap L v - q.endCenter) q.endCenter
  rw [sub_add_cancel, hψ] at hn
  refine (mem_puncturedSphereTruncation_plumbed_iff hq hr).2
    ⟨?_, ?_, by linarith, by linarith [hqr.2]⟩
  · rw [hψ, mul_div_assoc]
    gcongr
  · rw [norm_plumbingMap_sub_plumbingMap hq, mul_div_assoc]
    gcongr

/-- A point of the truncation of the plumbed sphere inside the middle circle is the image of a point
of the part of the inserted sphere. -/
private theorem exists_plumbingMap_eq_of_mem_puncturedSphereTruncation_plumbed (hq : q ≠ inf)
    (hr : r ≠ inf) (hR : L / 2 ≤ R) {w : ℂ}
    (hw : w ∈ puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R)
    (h : ‖w - q.endCenter‖ < Real.exp (-(π * L)) / 2) :
    ∃ v ∈ truncation R, ‖v‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹ ∧ q.plumbingMap L v = w := by
  obtain ⟨h₀, h₁, -, -⟩ := (mem_puncturedSphereTruncation_plumbed_iff hq hr).1 hw
  obtain ⟨v, rfl⟩ : ∃ v, q.plumbingMap L v = w :=
    ⟨(w - q.endCenter) / q.plumbingFactor L, by
      rw [plumbingMap_apply, mul_div_cancel₀ _ (q.plumbingFactor_ne_zero L), add_sub_cancel]⟩
  have hψ := norm_plumbingMap_sub_plumbingMap (L := L) hq v 0
  rw [plumbingMap_zero, sub_zero] at hψ
  rw [hψ] at h h₀
  rw [norm_plumbingMap_sub_plumbingMap hq] at h₁
  have hm : 0 < Real.exp (-(π * L)) ^ 2 / 4 := by positivity
  have hv : ‖v‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹ := by
    refine le_of_mul_le_mul_left (h.le.trans_eq ?_) hm
    field_simp
    ring
  refine ⟨v, (mem_truncation_iff_of_ne (q := zero) (r := one) (by decide) (by decide)
    (by decide)).2 ⟨?_, ?_, hv.trans ?_⟩, hv, rfl⟩
  · rw [endCenter_zero, sub_zero]
    exact le_of_mul_le_mul_left (by linarith) hm
  · rw [endCenter_one]
    exact le_of_mul_le_mul_left (by linarith) hm
  · rw [← Real.exp_neg]
    gcongr
    nlinarith [Real.pi_pos]

/-- **The truncations of a plumbed sphere are cut by the middle circle of the neck into parts of
truncations of the two thrice-punctured spheres.** For a neck length `L ≥ 0` and `R ≥ L / 2`, the
truncation `Σ_R` of the plumbed sphere is the part of the truncation `S_R` of the receiving sphere
up to the height `L / 2` of its end `q`, together with the image under the plumbing map of the part
of the truncation `S'_R` of the inserted sphere up to the height `L / 2` of its output end. -/
theorem preimage_puncturedSphereTruncation_plumbed (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    (hL : 0 ≤ L) (hR : L / 2 ≤ R) :
    Complex.equivRealProdCLM.symm ⁻¹'
        puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R =
      (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) ∪
        realChart (q.plumbingMap L) '' (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}) := by
  ext z
  simp only [mem_preimage, mem_union, mem_inter_iff, mem_image, mem_ofPred_eq]
  constructor
  · intro hz
    rcases le_or_gt (Real.exp (-(π * L)) / 2) ‖Complex.equivRealProdCLM.symm z - q.endCenter‖
      with h | h
    · obtain ⟨-, -, h₂, h₃⟩ := (mem_puncturedSphereTruncation_plumbed_iff hq hr).1 hz
      have hem : Real.exp (-(2 * π * R)) ≤ Real.exp (-(π * L)) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have hT := (mem_truncation_iff_of_ne hq hrq hr).2 ⟨by linarith, h₂, h₃⟩
      exact Or.inl ⟨hT, (endSign_mul_re_endCoord_le_half_iff hq hT).2 h⟩
    · obtain ⟨v, hv, hvm, hvz⟩ :=
        exists_plumbingMap_eq_of_mem_puncturedSphereTruncation_plumbed hq hr hR hz h
      refine Or.inr ⟨Complex.equivRealProdCLM v, ?_, ?_⟩
      · rw [ContinuousLinearEquiv.symm_apply_apply]
        exact ⟨hv, (endSign_inf_mul_re_endCoord_le_half_iff hv).2 hvm⟩
      · rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply, hvz,
          ContinuousLinearEquiv.apply_symm_apply]
  · rintro (⟨hz, h⟩ | ⟨z, ⟨hz, h⟩, rfl⟩)
    · exact mem_puncturedSphereTruncation_plumbed_of_le hq hrq hr hL hR hz
        ((endSign_mul_re_endCoord_le_half_iff hq hz).1 h)
    · rw [equivRealProdCLM_symm_realChart]
      exact plumbingMap_mem_puncturedSphereTruncation_plumbed hq hrq hr hL hR hz
        ((endSign_inf_mul_re_endCoord_le_half_iff hz).1 h)

end TauCeti.ThricePuncturedSphere.Puncture
