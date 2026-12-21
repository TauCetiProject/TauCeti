/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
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
theorem volume_ball_sep_inner_sub_mem_of_finrank_eq_two (hV : finrank ℝ V = 2) (x : V) {R : ℝ}
    (hR : 0 ≤ R) {e : V} (he : ‖e‖ = 1) {I : Set ℝ} (hI : MeasurableSet I) :
    volume {z ∈ ball x R | ⟪e, z - x⟫ ∈ I} =
      ∫⁻ s in I, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) := by
  have hm : MeasurableSet {z ∈ ball (0 : V) R | ⟪e, z⟫ ∈ I} :=
    measurableSet_ball.inter (hI.preimage (by fun_prop))
  have hx : {z ∈ ball x R | ⟪e, z - x⟫ ∈ I} =
      (fun z ↦ z - x) ⁻¹' {z ∈ ball (0 : V) R | ⟪e, z⟫ ∈ I} := by
    ext z
    simp [dist_eq_norm]
  have hrank : finrank ℝ (ℝ ∙ e)ᗮ = 1 := by
    have : Fact (finrank ℝ V = 1 + 1) := ⟨hV⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at he)
  rw [hx, (measurePreserving_sub_right volume x).measure_preimage hm.nullMeasurableSet,
    volume_sep_inner_mem_eq_setLIntegral e he measurableSet_ball.nullMeasurableSet hI]
  congr 1 with s
  have hsec : {y : (ℝ ∙ e)ᗮ | (y : V) + s • e ∈ ball (0 : V) R} =
      ball 0 √(R ^ 2 - s ^ 2) := by
    ext y
    rw [mem_ofPred, mem_ball_zero_iff, mem_ball_zero_iff, lt_sqrt (norm_nonneg y)]
    rw [← sq_lt_sq₀ (norm_nonneg _) hR, norm_add_smul_sq e he]
    exact lt_sub_iff_add_lt.symm
  rw [hsec, ← ofReal_measureReal measure_ball_lt_top.ne,
    volume_real_ball_of_finrank_eq_one hrank 0 (sqrt_nonneg _)]

/-- **The area of a circular segment.** In a two-dimensional real inner product space, the part of
the disc of centre `x` and radius `R ≥ 0` whose signed height along the unit vector `e`, measured
from `x`, exceeds `t` has area `R² arccos (t / R) - t √(R² - t²)`. Every real `t` is allowed: the
area is `0` for `t ≥ R` and `π R²` for `t ≤ -R`. -/
theorem volume_ball_inter_setOf_lt_inner_of_finrank_eq_two (hV : finrank ℝ V = 2) (x : V) {R : ℝ}
    (hR : 0 ≤ R) {e : V} (he : ‖e‖ = 1) (t : ℝ) :
    volume (ball x R ∩ {z | t < ⟪e, z - x⟫}) =
      ENNReal.ofReal (R ^ 2 * arccos (t / R) - t * √(R ^ 2 - t ^ 2)) := by
  rw [← setLIntegral_Ioi_two_mul_sqrt hR t]
  convert volume_ball_sep_inner_sub_mem_of_finrank_eq_two hV x hR he
    (measurableSet_Ioi (a := t)) using 2
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The lens of two balls of radius `R` with centres `x` and `y` is the disjoint union of two
segments, cut off by the perpendicular bisector of the centres. -/
private theorem ball_inter_ball_eq_union_and_disjoint {x y e : V} {r : ℝ} (hr : 0 < r)
    (he : ‖e‖ = 1) (hxy : y - x = r • e) (R : ℝ) :
    ball x R ∩ ball y R =
        ball x R ∩ {z | r / 2 < ⟪e, z - x⟫} ∪ ball y R ∩ {z | r / 2 ≤ ⟪-e, z - y⟫} ∧
      Disjoint (ball x R ∩ {z | r / 2 < ⟪e, z - x⟫})
        (ball y R ∩ {z | r / 2 ≤ ⟪-e, z - y⟫}) := by
  have hcut (z : V) : r / 2 < ⟪e, z - x⟫ ↔ ‖z - y‖ < ‖z - x‖ := by
    rw [norm_sub_lt_norm_sub_iff_inner_sub_lt (c := x), ← neg_sub y x, hxy]
    simp only [sub_self, norm_zero, inner_neg_right, real_inner_smul_right,
      real_inner_comm (z - x) e, norm_smul, norm_of_nonneg hr.le, he, mul_one]
    rw [← mul_lt_mul_iff_right₀ hr]
    constructor <;> intro h <;> linarith
  have hweak (z : V) : r / 2 ≤ ⟪-e, z - y⟫ ↔ ‖z - x‖ ≤ ‖z - y‖ := by
    rw [← not_lt (a := ‖z - y‖), ← hcut, sub_sub_sub_cancel_right z y x |>.symm, hxy]
    simp only [inner_neg_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one, not_lt]
    constructor <;> intro h <;> linarith
  constructor
  · ext z
    simp only [mem_inter_iff, mem_union, mem_ball, mem_ofPred_eq, dist_eq_norm, hcut, hweak]
    grind
  · apply disjoint_left.2
    intro z h₁ h₂
    simp only [mem_inter_iff, mem_ofPred_eq, hcut, hweak] at h₁ h₂
    exact h₁.2.not_ge h₂.2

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
  obtain ⟨hunion, hdisj⟩ := ball_inter_ball_eq_union_and_disjoint hr he hyx R
  have hm : MeasurableSet (ball y R ∩ {z | r / 2 ≤ ⟪-e, z - y⟫}) :=
    measurableSet_ball.inter (measurableSet_le measurable_const (by fun_prop))
  have hae : {z | r / 2 ≤ ⟪-e, z - y⟫} =ᵐ[volume] {z | r / 2 < ⟪-e, z - y⟫} := by
    have hne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    filter_upwards [setOf_inner_le_ae_eq_setOf_inner_lt (μ := volume) hne
      (⟪y, e⟫ - r / 2)] with z hz
    simp only [inner_neg_left, inner_sub_right, real_inner_comm e] at hz ⊢
    grind
  have hsqrt : √(4 * R ^ 2 - r ^ 2) = 2 * √(R ^ 2 - (r / 2) ^ 2) := by
    have hfactor : 4 * R ^ 2 - r ^ 2 = 2 ^ 2 * (R ^ 2 - (r / 2) ^ 2) := by ring
    rw [hfactor, sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]
  let A := R ^ 2 * arccos (r / 2 / R) - r / 2 * √(R ^ 2 - (r / 2) ^ 2)
  calc
    _ = ENNReal.ofReal A + ENNReal.ofReal A := by
      rw [hunion, measure_union hdisj hm,
        measure_congr (Filter.EventuallyEqSet.inter (s := ball y R) .rfl hae),
        volume_ball_inter_setOf_lt_inner_of_finrank_eq_two hV x hR he,
        volume_ball_inter_setOf_lt_inner_of_finrank_eq_two hV y hR (by rwa [norm_neg] : ‖-e‖ = 1)]
    _ = ENNReal.ofReal (2 * A) := by rw [← two_mul, ENNReal.ofReal_mul zero_le_two]; simp
    _ = _ := by
      unfold A
      rw [hsqrt, div_div]
      congr 1
      ring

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
