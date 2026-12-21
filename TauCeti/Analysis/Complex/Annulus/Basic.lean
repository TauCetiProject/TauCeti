/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Topology of the annulus

For `0 ≤ r₁ < r₂`, this file describes the open annulus `ball z₀ r₂ \ closedBall z₀ r₁` and the
closed annulus `closedBall z₀ r₂ \ ball z₀ r₁` in `ℂ`. For the centre `z₀ = 0` they are described
through the norm and through polar coordinates `(r, θ) ↦ r e^{iθ}`; the closure and the frontier
are computed for an arbitrary centre.

## Main results

* `TauCeti.Complex.isPreconnected_ball_diff_closedBall`: the open annulus centred at the origin is
  connected.
* `TauCeti.Complex.closure_ball_diff_closedBall`: the closure of the open annulus is the closed
  annulus.
* `TauCeti.Complex.sphere_subset_closure_ball_diff_closedBall`: that closure contains every circle
  with radius in `[r₁, r₂]`.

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

/-- A point outside the closed inner ball of an annulus with nonnegative inner radius is
nonzero. -/
theorem ne_zero_of_mem_annulus {r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) R \ closedBall 0 r) : z ≠ 0 := by
  rintro rfl
  exact hz.2 (mem_closedBall_self hr)

/-- On the annulus with reciprocal radii `ρ⁻¹` and `ρ`, the norm of the Laurent weight
`z ^ k` is bounded by `ρ ^ |k|`. -/
theorem norm_zpow_mul_zpow_neg_abs_le_one {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (k : ℤ) :
    ‖z‖ ^ k * ρ' ^ (-|k|) ≤ 1 := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hz_lt : ‖z‖ < ρ' := by
    simpa only [Metric.eball_ofReal, mem_ball_zero_iff] using hz.1
  have hz_gt : ρ'⁻¹ < ‖z‖ := not_le.1 (by simpa [mem_closedBall, dist_zero_right] using hz.2)
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, abs_of_nonneg (Int.natCast_nonneg n),
      _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos hρ'_pos n)).2 (pow_le_pow_left₀ (norm_nonneg _) hz_lt.le n)
  | negSucc n =>
    have habs : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, abs_neg, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]
    rw [habs, zpow_negSucc, _root_.zpow_neg, zpow_natCast, ← mul_inv, inv_le_one_iff₀]
    refine Or.inr ?_
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith [(inv_lt_iff_one_lt_mul₀ hρ'_pos).1 hz_gt])

/-- A smaller concentric annulus can be written with reciprocal radii after rescaling, with
room for a larger reciprocal annulus inside the original one. -/
theorem exists_symmetric_radii {r r' R' R : ℝ} (hr : 0 < r)
    (hrr' : r < r') (hr'R' : r' < R') (hR'R : R' < R) :
    ∃ s q ρ : ℝ, 0 < s ∧ 1 < q ∧ q < ρ ∧ s * q = R' ∧ s / q = r' ∧
      s * ρ ≤ R ∧ r * ρ ≤ s := by
  have hr' := hr.trans hrr'
  have hR' := hr'.trans hr'R'
  let s := Real.sqrt (r' * R')
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have he : s * s = r' * R' := Real.mul_self_sqrt (by positivity)
  have hq : s / r' = R' / s := (div_eq_div_iff hr'.ne' hs.ne').mpr (he.trans (mul_comm _ _))
  refine ⟨s, s / r', min (R / s) (s / r), hs, (one_lt_div hr').mpr ?_, lt_min ?_ ?_,
    ?_, ?_, ?_, ?_⟩
  · nlinarith
  · rw [hq]; exact (div_lt_div_iff_of_pos_right hs).mpr hR'R
  · exact div_lt_div_of_pos_left hs hr hrr'
  · rw [hq, mul_div_cancel₀ _ hs.ne']
  · field_simp
  · rw [mul_comm]; exact (le_div_iff₀ hs).mp (min_le_left _ _)
  · rw [mul_comm]; exact (le_div_iff₀ hr).mp (min_le_right _ _)

/-- Positive real scaling sends a reciprocal annulus into an annulus whose radii bound the
scaled radii. -/
theorem mapsTo_scaled_annulus {r R s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hu : s * ρ ≤ R) (hl : r * ρ ≤ s) :
    MapsTo (fun z : ℂ ↦ s * z) (ball 0 ρ \ closedBall 0 ρ⁻¹) (ball 0 R \ closedBall 0 r) := by
  intro z hz
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs.le] at hz ⊢
  exact ⟨(mul_lt_mul_of_pos_left hz.1 hs).trans_le hu,
    ((le_div_iff₀ hρ).mpr hl).trans_lt (by
      rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hz.2 hs)⟩

end TauCeti.Complex
