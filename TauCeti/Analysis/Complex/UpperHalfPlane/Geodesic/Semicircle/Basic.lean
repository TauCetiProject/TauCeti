/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

import TauCeti.Analysis.Complex.NormSq
import TauCeti.Topology.Circle.Metric

/-!
# Real-centered semicircles in the upper half-plane

A real-centered Euclidean circle restricts to a semicircle in the upper half-plane. The geodesic
line with two finite ideal endpoints is the semicircle with their midpoint as center and half their
distance as radius. The radius is smaller than the absolute value of the center exactly when both
endpoints are strictly on the same side of the imaginary axis. Dilation scales both the center
and the radius.

## Main declarations

* `TauCeti.UpperHalfPlane.semicircle` is the part of a real-centered Euclidean circle in `ℍ`.
* `TauCeti.UpperHalfPlane.range_geodesicLine_eq_semicircle` gives the semicircle of a geodesic
  with two finite ideal endpoints.
* `TauCeti.UpperHalfPlane.abs_sub_div_two_lt_abs_add_div_two_iff_mul_pos` characterizes the
  same-side endpoint condition.
* `TauCeti.UpperHalfPlane.dilation_smul_semicircle` gives the image of a semicircle under dilation.
* `TauCeti.UpperHalfPlane.exists_mem_semicircle_inter_semicircle` gives a sufficient condition
  for two semicircles to intersect in `ℍ`.
* `TauCeti.UpperHalfPlane.norm_bounds_of_mem_semicircle` bounds the norm of a point on a semicircle.

## References

* The authors of `lean-low-dimensional-topology` supply the semicircle intersection criterion
  and the dilation formula. The intersection witness uses `TauCeti.exists_arccos_sub_arccos_eq`.
  The radial bounds correspond to the local proof `hnorm` on lines 106–112.
  [TranslatedLineProjectionWidth.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Metric/TranslatedLineProjectionWidth.lean#L17-L124),
  [Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Matrix.SpecialLinearGroup (dilation)
open scoped MatrixGroups OnePoint Pointwise UpperHalfPlane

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

/-- A geodesic line with finite ideal endpoints `e₀` and `e₁` is the semicircle whose center
is the midpoint and whose radius is half the distance between the endpoints. -/
theorem range_geodesicLine_eq_semicircle {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) :
    Set.range (geodesicLine g) = semicircle ((e₀ + e₁) / 2) (|e₁ - e₀| / 2) := by
  ext z
  rw [mem_range_geodesicLine_iff_normSq_eq h₀ h₁, mem_semicircle,
    ← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (abs_nonneg _) zero_le_two),
    Complex.sq_norm, Complex.normSq_sub_ofReal, Complex.normSq_apply,
    _root_.UpperHalfPlane.coe_re, _root_.UpperHalfPlane.coe_im, div_pow, sq_abs]
  constructor <;> intro h <;> linear_combination h

/-- The radius of the semicircle with endpoints `e₀` and `e₁` is smaller than the absolute
value of its center exactly when the endpoints are strictly on the same side of `0`. -/
theorem abs_sub_div_two_lt_abs_add_div_two_iff_mul_pos (e₀ e₁ : ℝ) :
    |e₁ - e₀| / 2 < |(e₀ + e₁) / 2| ↔ 0 < e₀ * e₁ := by
  rw [abs_div, abs_two, div_lt_div_iff_of_pos_right zero_lt_two, ← sq_lt_sq, ← sub_pos]
  have h : (e₀ + e₁) ^ 2 - (e₁ - e₀) ^ 2 = 4 * (e₀ * e₁) := by ring
  rw [h, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)]

/-- Dilation multiplies the center and radius of a semicircle by its scale factor. -/
@[simp]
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

/-- Two real-centered semicircles meet in `ℍ` if the first radius is nonnegative and
the squared distance between the centers lies strictly between the squares of the difference
and the sum of the radii. -/
theorem exists_mem_semicircle_inter_semicircle {c d r s : ℝ} (hr : 0 ≤ r)
    (hlo : (r - s) ^ 2 < (d - c) ^ 2) (hhi : (d - c) ^ 2 < (r + s) ^ 2) :
    ∃ z, z ∈ semicircle c r ∧ z ∈ semicircle d s := by
  have hrs : 0 < r * s := by nlinarith only [hlo.trans hhi]
  have hs : 0 < s := pos_of_mul_pos_right hrs hr
  have hr' : 0 < r := pos_of_mul_pos_left hrs hs.le
  have hdc : d ≠ c := sub_ne_zero.mp (sq_pos_iff.mp ((sq_nonneg (r - s)).trans_lt hlo))
  let k := (r ^ 2 + s ^ 2 - (d - c) ^ 2) / (2 * r * s)
  have hden : 0 < 2 * r * s := mul_pos (mul_pos zero_lt_two hr') hs
  have hk₁ : -1 < k := (lt_div_iff₀ hden).2 (by nlinarith only [hhi])
  have hk₂ : k < 1 := (div_lt_iff₀ hden).2 (by nlinarith only [hlo])
  let γ := Real.arccos k
  have hγ : 0 < γ := Real.arccos_pos.mpr hk₂
  have hγπ : γ < Real.pi := Real.arccos_lt_pi.mpr hk₁
  have hcos : (d - c) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ := by
    rw [show Real.cos γ = k from Real.cos_arccos hk₁.le hk₂.le]
    dsimp only [k]
    rw [mul_div_cancel₀ _ hden.ne', sub_sub_cancel]
  obtain ⟨x, y, hy, hc, hd⟩ :
      ∃ x y : ℝ, 0 < y ∧ (x - c) ^ 2 + y ^ 2 = r ^ 2 ∧ (x - d) ^ 2 + y ^ 2 = s ^ 2 := by
    rcases lt_or_gt_of_ne hdc with hdc | hcd
    · obtain ⟨x, y, hy, hc, hd, _⟩ :=
        TauCeti.exists_arccos_sub_arccos_eq hr' hs hγ hγπ (sub_pos.mpr hdc)
          (by simpa only [sub_sq_comm c d] using hcos)
      exact ⟨x, y, hy, hc, hd⟩
    · obtain ⟨x, y, hy, hd, hc, _⟩ :=
        TauCeti.exists_arccos_sub_arccos_eq hs hr' hγ hγπ (sub_pos.mpr hcd) (by
          simpa only [add_comm (s ^ 2) (r ^ 2), mul_right_comm (2 : ℝ) s r] using hcos)
      exact ⟨x, y, hy, hc, hd⟩
  have hmem {a ρ : ℝ} (hρ : 0 ≤ ρ) (h : (x - a) ^ 2 + y ^ 2 = ρ ^ 2) :
      _root_.UpperHalfPlane.mk ⟨x, y⟩ hy ∈ semicircle a ρ := by
    rwa [mem_semicircle, ← sq_eq_sq₀ (norm_nonneg _) hρ, Complex.sq_norm,
      _root_.UpperHalfPlane.coe_mk, Complex.normSq_sub_ofReal]
  exact ⟨_, hmem hr hc, hmem hs.le hd⟩

/-- The norm of a point on a real-centered semicircle is between the absolute value
of the center minus the radius and the absolute value of the center plus the radius. -/
theorem norm_bounds_of_mem_semicircle {c r : ℝ} {z : ℍ} (hz : z ∈ semicircle c r) :
    |c| - r ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ |c| + r := by
  have h := abs_norm_sub_norm_le (z : ℂ) (c : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, mem_semicircle.mp hz, abs_sub_le_iff] at h
  exact ⟨sub_le_comm.mp h.2, sub_le_iff_le_add'.mp h.1⟩

end TauCeti.UpperHalfPlane
