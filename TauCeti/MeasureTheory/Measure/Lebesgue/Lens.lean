/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Semicircle
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Circular segments and the lens of two equal discs

The area of the part of a planar disc of radius `R` on one side of a line at signed distance `t`
from its centre is `R² arccos (t / R) - t √(R² - t²)`. Two discs of the same radius `R` whose
centres have distance `r` meet in a lens, which the perpendicular bisector of the centres cuts into
two congruent segments at distance `r / 2`; its area is
`2 R² arccos (r / (2 R)) - (r / 2) √(4 R² - r²)`.

The plane is any two-dimensional real inner product space. Both formulas hold for every `0 ≤ R` and
all `t` and `r`: `arccos` is constant outside `[-1, 1]` and the square root of a negative number is
`0`, so that the segment formula gives `0` for `t ≥ R` and the area `π R²` for `t ≤ -R`, and the
lens formula gives `0` for `r ≥ 2 R`.

## Main results

* `TauCeti.volume_ball_inter_setOf_lt_inner_of_finrank_eq_two`: the area of a circular segment.
* `TauCeti.volume_ball_inter_ball_of_finrank_eq_two`: the area of the lens.
* `TauCeti.volume_ball_inter_ball_two`: the area of the lens in `EuclideanSpace ℝ (Fin 2)`, for
  every real `R`, with the empty case split off.

## References

* S. N. Chiu, D. Stoyan, W. S. Kendall, J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley (2013), Example 5.5, (5.50)–(5.51), p. 173.
* J. Illian, A. Penttinen, H. Stoyan, D. Stoyan, *Statistical Analysis and Modelling of Spatial
  Point Patterns*, Wiley (2008), (6.3.6), p. 376.
-/

public section

open MeasureTheory Metric Module Real Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The heights of the points of a planar disc of radius `R ≥ 0` along a unit vector `e`, measured
from the centre, are distributed with the length `2 √(R² - s²)` of the chord at height `s` as
density. -/
private theorem map_inner_restrict_ball (hV : finrank ℝ V = 2) (x : V) {R : ℝ}
    (hR : 0 ≤ R) {e : V} (he : ‖e‖ = 1) :
    (volume.restrict (ball x R)).map (fun z ↦ ⟪e, z - x⟫) =
      volume.withDensity fun s ↦ ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) := by
  ext I hI
  have hmeas : Measurable fun z ↦ ⟪e, z - x⟫ := by fun_prop
  have hm : MeasurableSet (ball (0 : V) R ∩ {z | ⟪e, z⟫ ∈ I}) :=
    measurableSet_ball.inter (hI.preimage (by fun_prop))
  have hx : (fun z ↦ ⟪e, z - x⟫) ⁻¹' I ∩ ball x R =
      (fun z ↦ z - x) ⁻¹' (ball (0 : V) R ∩ {z | ⟪e, z⟫ ∈ I}) := by
    ext z
    simp [dist_eq_norm, and_comm]
  have hrank : finrank ℝ (ℝ ∙ e)ᗮ = 1 := by
    have : Fact (finrank ℝ V = 1 + 1) := ⟨hV⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at he)
  rw [Measure.map_apply hmeas hI, Measure.restrict_apply (hmeas hI), withDensity_apply _ hI, hx,
    (measurePreserving_sub_right volume x).measure_preimage hm.nullMeasurableSet,
    volume_eq_lintegral_volume_hyperplaneSection e he hm.nullMeasurableSet,
    ← lintegral_indicator hI]
  congr 1 with s
  by_cases hs : s ∈ I
  · -- The chord at height `s` is the interval of radius `√(R² - s²)` in the line `e⊥`.
    have hsec : {y : (ℝ ∙ e)ᗮ | (y : V) + s • e ∈ ball (0 : V) R ∩ {z | ⟪e, z⟫ ∈ I}} =
        ball 0 √(R ^ 2 - s ^ 2) := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, inner_add_smul e he, hs, and_true]
      rw [mem_ball_zero_iff, mem_ball_zero_iff, lt_sqrt (norm_nonneg y), lt_sub_iff_add_lt,
        ← norm_add_smul_sq e he, sq_lt_sq₀ (norm_nonneg _) hR]
    rw [hsec, indicator_of_mem hs, ← ofReal_measureReal measure_ball_lt_top.ne,
      volume_real_ball_of_finrank_eq_one hrank 0 (sqrt_nonneg _)]
  · simp [inner_add_smul e he, hs]

/-- The integral of the chord lengths of a disc of radius `R ≥ 0` over the heights above `t`. -/
private theorem setLIntegral_Ioi_two_mul_sqrt {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) =
      ENNReal.ofReal (R ^ 2 * arccos (t / R) - t * √(R ^ 2 - t ^ 2)) := by
  have hzero {s : ℝ} (hs : R ≤ s) : √(R ^ 2 - s ^ 2) = 0 :=
    sqrt_eq_zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hR hs 2))
  have hint : ∫⁻ s in Ioi t, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) =
      ∫⁻ s in Ioc t R, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1 with s
    by_cases hs : s ≤ R
    · simp [indicator_apply, hs]
    · simp [indicator_apply, hs, hzero (not_le.1 hs).le]
  have hval := integral_sqrt_const_sq_sub_sq_right hR t
  rw [hint]
  rcases le_total t R with ht | ht
  · rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun s : ℝ ↦ 2 * √(R ^ 2 - s ^ 2)).integrableOn_Ioc)
      (ae_of_all _ fun s ↦ by positivity), ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, hval, mul_div_cancel₀ _ two_ne_zero]
  · rw [Ioc_eq_empty ht.not_gt, setLIntegral_empty, hzero ht, mul_zero, sub_zero]
    rcases hR.eq_or_lt with rfl | hR
    · simp
    · simp [arccos_eq_zero.2 ((one_le_div hR).2 ht)]

/-- **The area of a circular segment.** In a two-dimensional real inner product space, the part of
the disc of centre `x` and radius `R ≥ 0` whose signed height along the unit vector `e`, measured
from `x`, exceeds `t` has area `R² arccos (t / R) - t √(R² - t²)`. Every real `t` is allowed: the
area is `0` for `t ≥ R` and `π R²` for `t ≤ -R`. -/
theorem volume_ball_inter_setOf_lt_inner_of_finrank_eq_two (hV : finrank ℝ V = 2) (x : V) {R : ℝ}
    (hR : 0 ≤ R) {e : V} (he : ‖e‖ = 1) (t : ℝ) :
    volume (ball x R ∩ {z | t < ⟪e, z - x⟫}) =
      ENNReal.ofReal (R ^ 2 * arccos (t / R) - t * √(R ^ 2 - t ^ 2)) := by
  have hmeas : Measurable fun z ↦ ⟪e, z - x⟫ := by fun_prop
  rw [← setLIntegral_Ioi_two_mul_sqrt hR t, ← withDensity_apply _ measurableSet_Ioi,
    ← map_inner_restrict_ball hV x hR he, Measure.map_apply hmeas measurableSet_Ioi,
    Measure.restrict_apply (hmeas measurableSet_Ioi), inter_comm]
  simp only [preimage, mem_Ioi]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The lens of two balls of radius `R` with centres `x` and `y` is the disjoint union of two
segments, cut off by the perpendicular bisector of the centres. -/
private theorem ball_inter_ball_eq_union_and_disjoint {x y e : V} {r : ℝ} (hr : 0 ≤ r)
    (he : ‖e‖ = 1) (hxy : y - x = r • e) (R : ℝ) :
    ball x R ∩ ball y R =
        ball x R ∩ {z | r / 2 < ⟪e, z - x⟫} ∪ ball y R ∩ {z | r / 2 ≤ ⟪-e, z - y⟫} ∧
      Disjoint (ball x R ∩ {z | r / 2 < ⟪e, z - x⟫})
        (ball y R ∩ {z | r / 2 ≤ ⟪-e, z - y⟫}) := by
  have hz (z : V) : z - y = (z - x) - r • e := by rw [← hxy]; abel
  have hheight (z : V) : ⟪-e, z - y⟫ = r - ⟪e, z - x⟫ := by
    rw [hz, inner_neg_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he]
    ring
  have hnorm (z : V) : ‖z - y‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * r * (⟪e, z - x⟫ - r / 2) := by
    rw [hz, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, he,
      norm_of_nonneg hr]
    ring
  refine ⟨?_, disjoint_left.2 fun z h₁ h₂ ↦ ?_⟩
  swap
  · have h₁' : r / 2 < ⟪e, z - x⟫ := h₁.2
    have h₂' : r / 2 ≤ ⟪-e, z - y⟫ := h₂.2
    rw [hheight] at h₂'
    linarith
  ext z
  simp only [mem_inter_iff, mem_union, mem_ball, mem_ofPred_eq, dist_eq_norm, hheight]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, ?_⟩
  · rcases lt_or_ge (r / 2) ⟪e, z - x⟫ with h | h
    · exact Or.inl ⟨h₁, h⟩
    · exact Or.inr ⟨h₂, by linarith⟩
  · rintro (⟨h₁, h⟩ | ⟨h₂, h⟩)
    · refine ⟨h₁, (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        |>.trans_lt h₁⟩
      nlinarith [hnorm z]
    · refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        |>.trans_lt h₂, h₂⟩
      nlinarith [hnorm z]

/-- **The area of the lens of two equal discs.** In a two-dimensional real inner product space,
two discs of radius `R ≥ 0` whose centres have distance `r = ‖x - y‖` meet in a set of area
`2 R² arccos (r / (2 R)) - (r / 2) √(4 R² - r²)`. For `r ≥ 2 R` both sides are `0`. -/
theorem volume_ball_inter_ball_of_finrank_eq_two (hV : finrank ℝ V = 2) (x y : V) {R : ℝ}
    (hR : 0 ≤ R) :
    volume (ball x R ∩ ball y R) =
      ENNReal.ofReal (2 * R ^ 2 * arccos (‖x - y‖ / (2 * R)) -
        ‖x - y‖ / 2 * √(4 * R ^ 2 - ‖x - y‖ ^ 2)) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [inter_self, ← ofReal_measureReal measure_ball_lt_top.ne,
      volume_real_ball_of_finrank_eq_two hV x hR]
    simp only [sub_self, norm_zero, zero_div, arccos_zero, zero_mul, sub_zero]
    ring_nf
  rw [norm_sub_rev]
  set r := ‖y - x‖
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  have he : ‖r⁻¹ • (y - x)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hxy.symm)
  set e := r⁻¹ • (y - x) with he_def
  have hyx : y - x = r • e := by rw [he_def, smul_inv_smul₀ hr.ne']
  obtain ⟨hunion, hdisj⟩ := ball_inter_ball_eq_union_and_disjoint hr.le he hyx R
  have hm : MeasurableSet (ball y R ∩ {z | r / 2 ≤ ⟪-e, z - y⟫}) :=
    measurableSet_ball.inter (measurableSet_le measurable_const (by fun_prop))
  -- The two segments have the same area; whether the chord belongs to one does not matter.
  have hsegment : volume (ball y R ∩ {z | r / 2 ≤ ⟪-e, z - y⟫}) =
      ENNReal.ofReal (R ^ 2 * arccos (r / 2 / R) - r / 2 * √(R ^ 2 - (r / 2) ^ 2)) := by
    have hmeas : Measurable fun z ↦ ⟪-e, z - y⟫ := by fun_prop
    rw [← setLIntegral_Ioi_two_mul_sqrt hR, setLIntegral_congr Ioi_ae_eq_Ici,
      ← withDensity_apply _ measurableSet_Ici,
      ← map_inner_restrict_ball hV y hR (by rwa [norm_neg] : ‖-e‖ = 1),
      Measure.map_apply hmeas measurableSet_Ici, Measure.restrict_apply (hmeas measurableSet_Ici),
      inter_comm]
    simp only [preimage, mem_Ici]
  have hsqrt : √(4 * R ^ 2 - r ^ 2) = 2 * √(R ^ 2 - (r / 2) ^ 2) := by
    rw [show 4 * R ^ 2 - r ^ 2 = 2 ^ 2 * (R ^ 2 - (r / 2) ^ 2) by ring,
      sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]
  rw [hunion, measure_union hdisj hm, hsegment,
    volume_ball_inter_setOf_lt_inner_of_finrank_eq_two hV x hR he, ← two_mul,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, hsqrt, div_div]
  ring_nf

/-- **The planar lens.** For points `x` and `y` of the Euclidean plane at distance `r = ‖x - y‖`
and every real `R`, the open discs of radius `R` about `x` and `y` are disjoint if `2 R ≤ r`, in
particular if `R ≤ 0`, and otherwise meet in a set of area
`2 R² arccos (r / (2 R)) - (r / 2) √(4 R² - r²)`. -/
theorem volume_ball_inter_ball_two (R : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    volume (ball x R ∩ ball y R) =
      if 2 * R ≤ ‖x - y‖ then 0 else
        ENNReal.ofReal (2 * R ^ 2 * arccos (‖x - y‖ / (2 * R)) -
          ‖x - y‖ / 2 * √(4 * R ^ 2 - ‖x - y‖ ^ 2)) := by
  split_ifs with h
  · rw [(ball_disjoint_ball (by rwa [dist_eq_norm, ← two_mul])).inter_eq, measure_empty]
  · exact volume_ball_inter_ball_of_finrank_eq_two finrank_euclideanSpace_fin x y
      (by linarith [norm_nonneg (x - y)])

end TauCeti
