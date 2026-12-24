/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.ImaginaryAxisProjection
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-!
# Twist displacement with a cuff on the imaginary axis

In the upper half-plane, put the lifted cuff on the imaginary axis and use the dilation by
`exp L` for one period. A seam lift with both ideal endpoints on one side of the cuff is a
semicircle of radius strictly smaller than the absolute value of its center. Disjointness from
its one-period translate bounds the diameter of its projection coordinate `log ‖z‖` by `L`.
For two such seam lifts, the triangle inequality for the projected crossing endpoints bounds
the absolute twist by twice the period plus the two crossing distances.

## Main declarations

* `TauCeti.UpperHalfPlane.semicircle` is the part of a real-centered Euclidean circle in `ℍ`.
* `TauCeti.UpperHalfPlane.dilation_smul_semicircle` gives the translated semicircle.
* `TauCeti.UpperHalfPlane.log_norm_dilation_smul` gives the shift in the projection coordinate.
* `TauCeti.UpperHalfPlane.dist_log_norm_le_of_disjoint_dilation_semicircle` bounds the width of
  the projection from the one-period disjointness assumption.
* `TauCeti.UpperHalfPlane.abs_twist_le_of_disjoint_dilation_semicircles` is the normalized
  twist displacement estimate.

## References

* The authors of `lean-low-dimensional-topology` supply the semicircle intersection and
  width argument and the four-point projection comparison.
  [TranslatedLineProjectionWidth.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Metric/TranslatedLineProjectionWidth.lean#L17-L120),
  [AxisTwistDistanceLowerBound.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Metric/AxisTwistDistanceLowerBound.lean#L33-L53),
  [Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Matrix.SpecialLinearGroup (dilation)
open scoped Pointwise UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- The part of the Euclidean circle of center `c` and radius `r` in the upper half-plane. -/
noncomputable def semicircle (c r : ℝ) : Set ℍ :=
  (fun z : ℍ ↦ (z : ℂ)) ⁻¹' Metric.sphere (c : ℂ) r

/-- A semicircle is the preimage of its Euclidean circle under the inclusion into `ℂ`. -/
theorem semicircle_eq_preimage_sphere (c r : ℝ) :
    semicircle c r = (fun z : ℍ ↦ (z : ℂ)) ⁻¹' Metric.sphere (c : ℂ) r :=
  (rfl)

/-- A point lies on the semicircle exactly when its Euclidean distance from the center is `r`. -/
@[simp]
theorem mem_semicircle {c r : ℝ} {z : ℍ} : z ∈ semicircle c r ↔ ‖(z : ℂ) - (c : ℂ)‖ = r := by
  simp only [semicircle_eq_preimage_sphere, Set.mem_preimage, Metric.mem_sphere, dist_eq_norm]

/-- Dilation shifts the signed arclength coordinate of the imaginary-axis projection. -/
@[simp]
theorem log_norm_dilation_smul (t : ℝ) (z : ℍ) :
    Real.log ‖((dilation t • z : ℍ) : ℂ)‖ = t + Real.log ‖(z : ℂ)‖ := by
  rw [coe_dilation_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr z.ne_zero), Real.log_exp]

/-- Dilation multiplies the center and radius of a semicircle by its scale factor. -/
theorem dilation_smul_semicircle (t c r : ℝ) :
    dilation t • semicircle c r = semicircle (Real.exp t * c) (Real.exp t * r) := by
  have hmem (z : ℍ) :
      dilation t • z ∈ semicircle (Real.exp t * c) (Real.exp t * r) ↔ z ∈ semicircle c r := by
    rw [mem_semicircle, mem_semicircle, coe_dilation_smul, Complex.ofReal_mul, ← mul_sub,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact ⟨mul_left_cancel₀ (Real.exp_ne_zero _), congrArg (Real.exp t * ·)⟩
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simpa only [smul_inv_smul] using (hmem ((dilation t)⁻¹ • z)).symm

private theorem exists_mem_semicircle_inter_semicircle {c d r s : ℝ} (hr : 0 ≤ r)
    (hlo : (r - s) ^ 2 < (d - c) ^ 2) (hhi : (d - c) ^ 2 < (r + s) ^ 2) :
    ∃ z, z ∈ semicircle c r ∧ z ∈ semicircle d s := by
  have hrs : 0 < r * s := by nlinarith only [hlo.trans hhi]
  have hs : 0 < s := pos_of_mul_pos_right hrs hr
  let D := d - c
  have hD : D ≠ 0 := by
    intro h
    have hpos : 0 < D ^ 2 := (sq_nonneg _).trans_lt hlo
    simp [h] at hpos
  -- The radical axis determines the real part offset from `c`.
  let x := (D ^ 2 + r ^ 2 - s ^ 2) / (2 * D)
  let ySq := r ^ 2 - x ^ 2
  have hx : x * (2 * D) = D ^ 2 + r ^ 2 - s ^ 2 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hD)
  have hySqMul : (2 * D) ^ 2 * ySq = ((r + s) ^ 2 - D ^ 2) * (D ^ 2 - (r - s) ^ 2) := by
    calc
      _ = (2 * D) ^ 2 * r ^ 2 - (x * (2 * D)) ^ 2 := by dsimp only [ySq]; ring
      _ = _ := by rw [hx]; ring
  have hySq : 0 < ySq := by
    apply pos_of_mul_pos_right _ (sq_nonneg (2 * D))
    rw [hySqMul]
    exact mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlo)
  let z := _root_.UpperHalfPlane.mk ⟨c + x, Real.sqrt ySq⟩ (Real.sqrt_pos.mpr hySq)
  have hz : (z : ℂ) = ⟨c + x, Real.sqrt ySq⟩ := _root_.UpperHalfPlane.coe_mk _ _
  refine ⟨z, (mem_semicircle).2 ((sq_eq_sq₀ (norm_nonneg _) hr).1 ?_),
    (mem_semicircle).2 ((sq_eq_sq₀ (norm_nonneg _) hs.le).1 ?_)⟩
  all_goals
    simp only [Complex.sq_norm, Complex.normSq_sub_ofReal, hz, Real.sq_sqrt hySq.le, ySq]
  · ring
  · dsimp only [D] at hx
    linear_combination -hx

private theorem abs_center_add_radius_le_of_disjoint_dilation {c r L : ℝ}
    (hrc : r < |c|) (hL : 0 < L)
    (hdis : Disjoint (semicircle c r) (dilation L • semicircle c r)) :
    |c| + r ≤ Real.exp L * (|c| - r) := by
  rw [dilation_smul_semicircle] at hdis
  by_contra! hgap
  let k := Real.exp L
  have hk : 1 < k := Real.one_lt_exp_iff.mpr hL
  have hk₀ : 0 < k := Real.exp_pos L
  have hgap' : (k - 1) * |c| < (k + 1) * r := by
    dsimp only [k]
    nlinarith only [hgap]
  have hr : 0 < r :=
    pos_of_mul_pos_right
      ((mul_nonneg (sub_nonneg.mpr hk.le) (abs_nonneg c)).trans_lt hgap')
      (add_nonneg hk₀.le zero_le_one)
  have hscaled (a : ℝ) : |k * a - a| = (k - 1) * |a| := by
    rw [← sub_one_mul, abs_mul, abs_of_pos (sub_pos.mpr hk)]
  have hlo : (r - k * r) ^ 2 < (k * c - c) ^ 2 := by
    rw [sq_lt_sq, abs_sub_comm r (k * r), hscaled r, hscaled c, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hrc (sub_pos.mpr hk)
  have hhi : (k * c - c) ^ 2 < (r + k * r) ^ 2 := by
    rw [sq_lt_sq, hscaled c, abs_of_pos (add_pos hr (mul_pos hk₀ hr))]
    simpa only [add_mul, one_mul, add_comm (k * r) r] using hgap'
  obtain ⟨z, hz, hz'⟩ := exists_mem_semicircle_inter_semicircle hr.le hlo hhi
  exact Set.disjoint_left.mp hdis hz hz'

private theorem norm_bounds_of_mem_semicircle {c r : ℝ} {z : ℍ} (hz : z ∈ semicircle c r) :
    |c| - r ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ |c| + r := by
  have h := abs_norm_sub_norm_le (z : ℂ) (c : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, mem_semicircle.mp hz, abs_sub_le_iff] at h
  exact ⟨sub_le_comm.mp h.2, sub_le_iff_le_add'.mp h.1⟩

/-- A semicircle away from the imaginary axis and disjoint from its period-`L` translate has
imaginary-axis projection coordinate diameter at most `L`. -/
theorem dist_log_norm_le_of_disjoint_dilation_semicircle {c r L : ℝ}
    (hrc : r < |c|) (hL : 0 < L)
    (hdis : Disjoint (semicircle c r) (dilation L • semicircle c r))
    {z w : ℍ} (hz : z ∈ semicircle c r) (hw : w ∈ semicircle c r) :
    dist (Real.log ‖(z : ℂ)‖) (Real.log ‖(w : ℂ)‖) ≤ L := by
  have hend := abs_center_add_radius_le_of_disjoint_dilation hrc hL hdis
  have hdiff {u v : ℍ} (hu : u ∈ semicircle c r) (hv : v ∈ semicircle c r) :
      Real.log ‖(u : ℂ)‖ - Real.log ‖(v : ℂ)‖ ≤ L := by
    have hmul : ‖(u : ℂ)‖ ≤ Real.exp L * ‖(v : ℂ)‖ :=
      (norm_bounds_of_mem_semicircle hu).2.trans
        (hend.trans (mul_le_mul_of_nonneg_left (norm_bounds_of_mem_semicircle hv).1
          (Real.exp_pos L).le))
    have hlog := Real.log_le_log (norm_pos_iff.mpr u.ne_zero) hmul
    rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr v.ne_zero), Real.log_exp] at hlog
    exact sub_le_iff_le_add.mpr hlog
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hdiff hz hw, hdiff hw hz⟩

/-- For two semicircular seam lifts away from the imaginary axis, each disjoint from its
period-`L` translate, the absolute twist is bounded by `2 * L` plus the crossing distances
before and after the twist. -/
theorem abs_twist_le_of_disjoint_dilation_semicircles {a b r s L : ℝ}
    (hra : r < |a|) (hsb : s < |b|) (hL : 0 < L)
    (hB : Disjoint (semicircle a r) (dilation L • semicircle a r))
    (hC : Disjoint (semicircle b s) (dilation L • semicircle b s))
    {b₀ b₁ c₀ c₁ : ℍ} (hb₀ : b₀ ∈ semicircle a r) (hb₁ : b₁ ∈ semicircle a r)
    (hc₀ : c₀ ∈ semicircle b s) (hc₁ : c₁ ∈ semicircle b s) (t : ℝ) :
    |t| ≤ 2 * L + dist b₀ c₀ + dist b₁ (dilation t • c₁) := by
  let f (z : ℍ) := Real.log ‖(z : ℂ)‖
  have hf (z w : ℍ) : dist (f z) (f w) ≤ dist z w := by
    simpa only [f, NNReal.coe_one, one_mul] using lipschitzWith_log_norm.dist_le_mul z w
  have ht : |t| = dist (f (dilation t • c₁)) (f c₁) := by
    simp only [f, log_norm_dilation_smul, Real.dist_eq, add_sub_cancel_right]
  rw [ht]
  calc
    _ ≤ dist (f (dilation t • c₁)) (f b₁) + dist (f b₁) (f b₀) +
        dist (f b₀) (f c₀) + dist (f c₀) (f c₁) :=
      (dist_triangle _ (f c₀) _).trans (add_le_add_left (dist_triangle4 _ _ _ _) _)
    _ ≤ dist b₁ (dilation t • c₁) + L + dist b₀ c₀ + L := by
      gcongr
      · simpa only [dist_comm (f (dilation t • c₁)) (f b₁)] using hf b₁ (dilation t • c₁)
      · exact dist_log_norm_le_of_disjoint_dilation_semicircle hra hL hB hb₁ hb₀
      · exact hf _ _
      · exact dist_log_norm_le_of_disjoint_dilation_semicircle hsb hL hC hc₀ hc₁
    _ = _ := by ring

end TauCeti.UpperHalfPlane
