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
`Σ_R` into the corresponding parts of the truncations `S_R` and `S'_R`, once `R ≥ L / 2`: `Σ_R` is
the truncated plumbed sphere `TauCeti.ThricePuncturedSphere.Puncture.plumbedTruncation q L R`
(`TauCeti.ThricePuncturedSphere.Puncture.puncturedSphereTruncation_plumbedCenters_plumbedScales`).
Integrals over the truncations of the plumbed sphere are computed on the two thrice-punctured
spheres in this way.
-/

public section

open Set Real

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
private theorem re_endCoord_le_half_iff (hq : q ≠ inf) {w : ℂ} (hw : w ∈ truncation R) :
    (q.endCoord w).re ≤ L / 2 ↔ Real.exp (-(π * L)) / 2 ≤ ‖w - q.endCenter‖ := by
  rw [re_endCoord_le_iff hq (ne_endCenter ((mem_truncation.1 hw).imp_right And.left) q)]
  ring_nf

/-- The side of the middle circle on the inserted sphere. -/
private theorem neg_half_le_re_endCoord_inf_iff {w : ℂ} (hw : w ∈ truncation R) :
    -(L / 2) ≤ (inf.endCoord w).re ↔ ‖w‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹ := by
  rw [← not_lt, lt_neg, lt_neg_re_endCoord_inf_iff (mem_truncation.1 hw).1, not_lt,
    ← Real.exp_neg]
  ring_nf

/-- Membership in the truncation of the plumbed sphere, with twice the radius `m = exp (-πL)` of the
middle circle. -/
private theorem mem_puncturedSphereTruncation_plumbedCenters_plumbedScales_iff (hq : q ≠ inf)
    (hr : r ≠ inf) {w : ℂ} :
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
private theorem norm_plumbingMap_sub_plumbingMap_of_ne_inf (hq : q ≠ inf) (v v' : ℂ) :
    ‖q.plumbingMap L v - q.plumbingMap L v'‖ = Real.exp (-(π * L)) ^ 2 / 4 * ‖v - v'‖ := by
  rw [norm_plumbingMap_sub_plumbingMap, norm_plumbingFactor_eq_sq_div_of_ne_inf hq,
    show 2 * π * (L / 2) = π * L by ring]

/-- The part of the receiving sphere lies in the truncation of the plumbed sphere. -/
private theorem mem_puncturedSphereTruncation_plumbedCenters_plumbedScales_of_le (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hL : 0 ≤ L) (hR : L / 2 ≤ R) {w : ℂ} (hw : w ∈ truncation R)
    (h : (q.endCoord w).re ≤ L / 2) :
    w ∈ puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R := by
  obtain ⟨-, h₂, h₃⟩ := (mem_truncation_iff_of_ne hq hrq hr).1 hw
  -- `‖w - c_q‖ ≥ 2 ‖f‖`, and `‖ψ(1) - c_q‖ = ‖f‖`, for the plumbing factor `f`.
  have hf := two_mul_norm_plumbingFactor_le_norm_sub_endCenter hq hL
    (ne_endCenter ((mem_truncation.1 hw).imp_right And.left) q) h
  have h1 := norm_sub_le_norm_sub_add_norm_sub w (q.plumbingMap L 1) q.endCenter
  rw [plumbingMap_one_sub_endCenter] at h1
  rw [norm_plumbingFactor_eq_sq_div_of_ne_inf hq, show 2 * π * (L / 2) = π * L by ring] at hf h1
  have he := mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]) : Real.exp (-(2 * π * R)) ≤ 1)
    (sq_nonneg (Real.exp (-(π * L))))
  refine (mem_puncturedSphereTruncation_plumbedCenters_plumbedScales_iff hq hr).2
    ⟨?_, ?_, h₂, h₃⟩ <;>
    nlinarith [sq_nonneg (Real.exp (-(π * L)))]

/-- The plumbing map carries the disc of radius `2 exp (πL)` onto the disc of the middle circle,
of radius `exp (-πL) / 2` about `c_q`. -/
private theorem norm_le_iff_norm_plumbingMap_sub_endCenter_le (hq : q ≠ inf) {v : ℂ} :
    ‖v‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹ ↔
      ‖q.plumbingMap L v - q.endCenter‖ ≤ Real.exp (-(π * L)) / 2 := by
  have h := norm_sub_endCenter_div_plumbingFactor_le_iff hq L (L / 2) (w := q.plumbingMap L v)
  rw [plumbingMap_sub_endCenter_div_plumbingFactor, show 2 * π * (L / 2) = π * L by ring,
    show 2 * π * (L - L / 2) = π * L by ring] at h
  rwa [← Real.exp_neg, neg_neg]

/-- The image of the part of the inserted sphere lies in the truncation of the plumbed sphere. -/
private theorem plumbingMap_mem_puncturedSphereTruncation_plumbedCenters_plumbedScales
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hL : 0 ≤ L) (hR : L / 2 ≤ R) {v : ℂ}
    (hv : v ∈ truncation R)
    (h : ‖v‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹) : q.plumbingMap L v ∈
      puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R := by
  obtain ⟨h₀, h₁, -⟩ := (mem_truncation_iff_of_ne (q := zero) (r := one) (by decide) (by decide)
    (by decide)).1 hv
  rw [endCenter_zero, sub_zero] at h₀
  rw [endCenter_one] at h₁
  have hm₁ : Real.exp (-(π * L)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have he₁ : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hE₁ : 1 ≤ Real.exp (2 * π * R) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hψ := norm_plumbingMap_sub_plumbingMap_of_ne_inf (L := L) hq v 0
  rw [plumbingMap_zero, sub_zero] at hψ
  -- The image lies in the disc of the middle circle.
  have hle : Real.exp (-(π * L)) ^ 2 / 4 * ‖v‖ ≤ Real.exp (-(π * L)) / 2 :=
    hψ ▸ (norm_le_iff_norm_plumbingMap_sub_endCenter_le hq).1 h
  have hc := norm_sub_le_norm_sub_add_norm_sub q.endCenter (q.plumbingMap L v) r.endCenter
  rw [norm_sub_rev q.endCenter (q.plumbingMap L v), hψ, norm_endCenter_sub_endCenter hq hr hrq]
    at hc
  have hn := norm_add_le (q.plumbingMap L v - q.endCenter) q.endCenter
  rw [sub_add_cancel, hψ] at hn
  refine (mem_puncturedSphereTruncation_plumbedCenters_plumbedScales_iff hq hr).2
    ⟨?_, ?_, by linarith, by linarith [norm_endCenter_le_one q]⟩
  · rw [hψ, mul_div_assoc]
    gcongr
  · rw [norm_plumbingMap_sub_plumbingMap_of_ne_inf hq, mul_div_assoc]
    gcongr

/-- A point of the truncation of the plumbed sphere inside the middle circle is the image of a point
of the part of the inserted sphere. -/
private theorem exists_plumbingMap_eq_of_mem_puncturedSphereTruncation_plumbedCenters_plumbedScales
    (hq : q ≠ inf) (hr : r ≠ inf) (hR : L / 2 ≤ R) {w : ℂ}
    (hw : w ∈ puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R)
    (h : ‖w - q.endCenter‖ < Real.exp (-(π * L)) / 2) :
    ∃ v ∈ truncation R, ‖v‖ ≤ 2 * (Real.exp (-(π * L)))⁻¹ ∧ q.plumbingMap L v = w := by
  obtain ⟨h₀, h₁, -, -⟩ :=
    (mem_puncturedSphereTruncation_plumbedCenters_plumbedScales_iff hq hr).1 hw
  obtain ⟨v, rfl⟩ : ∃ v, q.plumbingMap L v = w := ⟨_, plumbingMap_sub_endCenter_div q L w⟩
  have hv := (norm_le_iff_norm_plumbingMap_sub_endCenter_le hq).2 h.le
  have hψ := norm_plumbingMap_sub_plumbingMap_of_ne_inf (L := L) hq v 0
  rw [plumbingMap_zero, sub_zero] at hψ
  rw [hψ] at h h₀
  rw [norm_plumbingMap_sub_plumbingMap_of_ne_inf hq] at h₁
  have hm : 0 < Real.exp (-(π * L)) ^ 2 / 4 := by positivity
  refine ⟨v, (mem_truncation_iff_of_ne (q := zero) (r := one) (by decide) (by decide)
    (by decide)).2 ⟨?_, ?_, hv.trans ?_⟩, hv, rfl⟩
  · rw [endCenter_zero, sub_zero]
    exact le_of_mul_le_mul_left (by linarith) hm
  · rw [endCenter_one]
    exact le_of_mul_le_mul_left (by linarith) hm
  · rw [← Real.exp_neg]
    gcongr
    nlinarith [Real.pi_pos]

/-- **The truncations of a plumbed sphere are the truncated plumbed spheres.** For a neck length
`L ≥ 0` and `R ≥ L / 2`, the truncation `Σ_R` of the plumbed sphere, as a sphere with three moving
input ends, is the truncated plumbed sphere: the part of the truncation `S_R` of the receiving
sphere up to the height `L / 2` of its end `q`, together with the image under the plumbing map of
the part of the truncation `S'_R` of the inserted sphere up to the height `L / 2` of its output
end. -/
theorem puncturedSphereTruncation_plumbedCenters_plumbedScales (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) (hL : 0 ≤ L) (hR : L / 2 ≤ R) :
    puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R =
      q.plumbedTruncation L R := by
  ext w
  rw [mem_plumbedTruncation_iff]
  constructor
  · intro hw
    rcases le_or_gt (Real.exp (-(π * L)) / 2) ‖w - q.endCenter‖ with h | h
    · obtain ⟨-, -, h₂, h₃⟩ :=
        (mem_puncturedSphereTruncation_plumbedCenters_plumbedScales_iff hq hr).1 hw
      have hem : Real.exp (-(2 * π * R)) ≤ Real.exp (-(π * L)) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have hT := (mem_truncation_iff_of_ne hq hrq hr).2 ⟨by linarith, h₂, h₃⟩
      exact Or.inl ⟨hT, (re_endCoord_le_half_iff hq hT).2 h⟩
    · obtain ⟨v, hv, hvm, hvz⟩ :=
        exists_plumbingMap_eq_of_mem_puncturedSphereTruncation_plumbedCenters_plumbedScales hq hr hR
          hw h
      exact Or.inr ⟨v, hv, (neg_half_le_re_endCoord_inf_iff hv).2 hvm, hvz⟩
  · rintro (⟨hw, h⟩ | ⟨v, hv, h, rfl⟩)
    · exact mem_puncturedSphereTruncation_plumbedCenters_plumbedScales_of_le hq hrq hr hL hR hw h
    · exact plumbingMap_mem_puncturedSphereTruncation_plumbedCenters_plumbedScales hq hrq hr hL hR
        hv ((neg_half_le_re_endCoord_inf_iff hv).1 h)

end TauCeti.ThricePuncturedSphere.Puncture
