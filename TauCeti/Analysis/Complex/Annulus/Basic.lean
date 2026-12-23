/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Topology of the annulus

For `0 ≤ r₁ < r₂`, this file describes the open annulus `ball z₀ r₂ \ closedBall z₀ r₁` and the
closed annulus `closedBall z₀ r₂ \ ball z₀ r₁` in `ℂ`. For the centre `z₀ = 0` they are described
through the norm, through polar coordinates `(r, θ) ↦ r e^{iθ}` and through log-polar coordinates
`w ↦ e^w`, which maps the strips `log r₁ ≤ Re w ≤ log r₂` and `log r₁ < Re w < log r₂` into the
closed and the open annulus; the closure and the frontier are computed for an arbitrary centre.
The file bounds Laurent weights on closed reciprocal annuli and shows how complex multiplication
scales the radii of open annuli.

## Main results

* `TauCeti.Complex.isPreconnected_ball_diff_closedBall`: the open annulus centred at the origin is
  connected.
* `TauCeti.Complex.closure_ball_diff_closedBall`: the closure of the open annulus is the closed
  annulus.
* `TauCeti.Complex.sphere_subset_closure_ball_diff_closedBall`: that closure contains every circle
  with radius in `[r₁, r₂]`.
* `TauCeti.Complex.mapsTo_exp_reProdIm_closedBall_diff_ball` and
  `TauCeti.Complex.mapsTo_exp_reProdIm_ball_diff_closedBall`: `exp` maps the rectangles
  `[log r₁, log r₂] × t` and `(log r₁, log r₂) × t` into the closed and the open annulus.

The frontier of the open annulus lies on the two boundary circles, by the metric-space lemma
`TauCeti.frontier_ball_inter_compl_closedBall_subset`.
-/

public section

open Complex Set Metric
open scoped ENNReal

namespace TauCeti.Complex

/-- The open annulus `ball 0 r₂ \ closedBall 0 r₁` is the set of points with norm in
`Ioo r₁ r₂`. -/
theorem ball_diff_closedBall_eq_preimage (r₁ r₂ : ℝ) :
    ball (0 : ℂ) r₂ \ closedBall 0 r₁ = norm ⁻¹' Ioo r₁ r₂ := by
  ext z
  simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_preimage,
    mem_Ioo]
  exact and_comm

/-- The closed annulus `closedBall 0 r₂ \ ball 0 r₁` is the set of points with norm in
`Icc r₁ r₂`. -/
theorem closedBall_diff_ball_eq_preimage (r₁ r₂ : ℝ) :
    closedBall (0 : ℂ) r₂ \ ball 0 r₁ = norm ⁻¹' Icc r₁ r₂ := by
  ext z
  simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, mem_preimage,
    mem_Icc]
  exact and_comm

/-- Log-polar coordinates: for `0 < r₁` and `0 < r₂`, `exp` maps the rectangle
`[log r₁, log r₂] × t` into the closed annulus `r₁ ≤ ‖z‖ ≤ r₂`. -/
theorem mapsTo_exp_reProdIm_closedBall_diff_ball {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (t : Set ℝ) :
    MapsTo exp (Icc (Real.log r₁) (Real.log r₂) ×ℂ t) (closedBall 0 r₂ \ ball 0 r₁) := by
  intro w hw
  have hw := (mem_reProdIm.1 hw).1
  rw [closedBall_diff_ball_eq_preimage, mem_preimage, norm_exp, mem_Icc]
  exact ⟨by simpa [Real.exp_log hr₁] using Real.exp_le_exp.2 hw.1,
    by simpa [Real.exp_log hr₂] using Real.exp_le_exp.2 hw.2⟩

/-- Log-polar coordinates: for `0 < r₁` and `0 < r₂`, `exp` maps the rectangle
`(log r₁, log r₂) × t` into the open annulus `r₁ < ‖z‖ < r₂`. -/
theorem mapsTo_exp_reProdIm_ball_diff_closedBall {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (t : Set ℝ) :
    MapsTo exp (Ioo (Real.log r₁) (Real.log r₂) ×ℂ t) (ball 0 r₂ \ closedBall 0 r₁) := by
  intro w hw
  have hw := (mem_reProdIm.1 hw).1
  rw [ball_diff_closedBall_eq_preimage, mem_preimage, norm_exp, mem_Ioo]
  exact ⟨by simpa [Real.exp_log hr₁] using Real.exp_lt_exp.2 hw.1,
    by simpa [Real.exp_log hr₂] using Real.exp_lt_exp.2 hw.2⟩

/-- Polar coordinates `(r, θ) ↦ r e^{iθ}` map `S × ℝ` onto the set of points with norm in `S`,
for any set `S` of nonnegative radii. -/
theorem image_polar_prod_univ {S : Set ℝ} (hS : S ⊆ Ici 0) :
    (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (S ×ˢ univ) = norm ⁻¹' S := by
  ext z
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    rw [mem_preimage, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hS hr)]
    exact hr
  · intro hz
    exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩

/-- The open annulus is connected. -/
theorem isPreconnected_ball_diff_closedBall {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) :
    IsPreconnected (ball (0 : ℂ) r₂ \ closedBall 0 r₁) := by
  rw [ball_diff_closedBall_eq_preimage,
    ← image_polar_prod_univ (S := Ioo r₁ r₂) fun r hr => hr₁.trans hr.1.le]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The closure of the open annulus centred at the origin is the closed annulus: the case
`z₀ = 0` of `closure_ball_diff_closedBall`, by polar coordinates. -/
private theorem closure_ball_zero_diff_closedBall_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    closure (ball (0 : ℂ) r₂ \ closedBall 0 r₁) = closedBall 0 r₂ \ ball 0 r₁ := by
  rw [ball_diff_closedBall_eq_preimage, closedBall_diff_ball_eq_preimage]
  refine Subset.antisymm
    (closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_norm)) ?_
  rw [← image_polar_prod_univ (S := Icc r₁ r₂) fun r hr => hr₁.trans hr.1,
    ← image_polar_prod_univ (S := Ioo r₁ r₂) fun r hr => hr₁.trans hr.1.le]
  have hcl : closure (Ioo r₁ r₂ ×ˢ (univ : Set ℝ)) = Icc r₁ r₂ ×ˢ univ := by
    rw [closure_prod_eq, closure_Ioo h.ne, closure_univ]
  rw [← hcl]
  exact image_closure_subset_closure_image (by fun_prop)

/-- The closure of the open annulus `r₁ < ‖z - z₀‖ < r₂` is the closed annulus
`r₁ ≤ ‖z - z₀‖ ≤ r₂`, for `0 ≤ r₁ < r₂` and any centre `z₀`. -/
theorem closure_ball_diff_closedBall {z₀ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    closure (ball z₀ r₂ \ closedBall z₀ r₁) = closedBall z₀ r₂ \ ball z₀ r₁ := by
  have hopen : ball z₀ r₂ \ closedBall z₀ r₁ =
      Homeomorph.subRight z₀ ⁻¹' (ball 0 r₂ \ closedBall 0 r₁) := by
    ext z
    rw [mem_preimage, Homeomorph.coe_subRight, mem_sdiff, mem_sdiff, mem_ball_iff_norm,
      mem_closedBall_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff]
  have hclosed : closedBall z₀ r₂ \ ball z₀ r₁ =
      Homeomorph.subRight z₀ ⁻¹' (closedBall 0 r₂ \ ball 0 r₁) := by
    ext z
    rw [mem_preimage, Homeomorph.coe_subRight, mem_sdiff, mem_sdiff, mem_ball_iff_norm,
      mem_closedBall_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff]
  rw [hopen, ← Homeomorph.preimage_closure, closure_ball_zero_diff_closedBall_zero hr₁ h, hclosed]

/-- For `0 ≤ r₁ < r₂`, every circle about `z₀` with radius in `[r₁, r₂]` lies in the closure of
the open annulus `r₁ < ‖z - z₀‖ < r₂`. -/
theorem sphere_subset_closure_ball_diff_closedBall {z₀ : ℂ} {r r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h : r₁ < r₂) (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) :
    sphere z₀ r ⊆ closure (ball z₀ r₂ \ closedBall z₀ r₁) := by
  intro w hw
  rw [mem_sphere_iff_norm] at hw
  rw [closure_ball_diff_closedBall hr₁ h, mem_sdiff, mem_closedBall_iff_norm, mem_ball_iff_norm,
    not_lt, hw]
  exact ⟨h₂, h₁⟩

/-- The Laurent weight normalized by the outer radius is bounded by one on the closed annulus
with reciprocal radii. -/
theorem norm_zpow_mul_zpow_neg_abs_le_one {ρ' : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) ρ' \ ball (0 : ℂ) ρ'⁻¹) (k : ℤ) :
    ‖z‖ ^ k * ρ' ^ (-|k|) ≤ 1 := by
  have hz_le : ‖z‖ ≤ ρ' := mem_closedBall_zero_iff.1 hz.1
  have hz_ge : ρ'⁻¹ ≤ ‖z‖ := not_lt.1 (by simpa only [mem_ball_zero_iff] using hz.2)
  rcases (norm_nonneg z |>.trans hz_le).eq_or_lt with hρ' | hρ'_pos
  · have hz_zero : ‖z‖ = 0 := le_antisymm (hz_le.trans_eq hρ'.symm) (norm_nonneg _)
    by_cases hk : k = 0
    · simp [hk]
    · rw [hz_zero, zero_zpow k hk, zero_mul]
      exact zero_le_one
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, abs_of_nonneg (Int.natCast_nonneg n),
      _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos hρ'_pos n)).2 (pow_le_pow_left₀ (norm_nonneg _) hz_le n)
  | negSucc n =>
    have habs : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, abs_neg, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]
    rw [habs, zpow_negSucc, _root_.zpow_neg, zpow_natCast, ← mul_inv, inv_le_one_iff₀]
    refine Or.inr ?_
    rw [← mul_pow]
    exact one_le_pow₀ ((inv_le_iff_one_le_mul₀ hρ'_pos).1 hz_ge)

/-- Multiplication by a nonzero complex number scales both radii of an open annulus by
its norm. -/
theorem mapsTo_scaled_annulus {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    MapsTo (c * ·) (ball 0 a \ closedBall 0 b) (ball 0 (‖c‖ * a) \ closedBall 0 (‖c‖ * b)) := by
  intro z hz
  simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, norm_mul] at hz ⊢
  exact ⟨mul_lt_mul_of_pos_left hz.1 (norm_pos_iff.mpr hc),
    mul_lt_mul_of_pos_left hz.2 (norm_pos_iff.mpr hc)⟩

end TauCeti.Complex
