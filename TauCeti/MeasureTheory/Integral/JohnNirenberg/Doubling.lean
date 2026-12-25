/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.Average.Oscillation.LevelShift

/-!
# Geometric decay of level sets of `BMO` functions on doubling spaces

Let `(X, μ)` be a pseudometric space equipped with a doubling measure `μ` with doubling constant
`D` (`TauCeti.IsDoubling μ D`), and let `f : X → F` be a function into a real normed space `F`.

This file provides the ball-comparison, stopping-radius, and Vitali covering lemmas for the
John–Nirenberg inequality on spaces of homogeneous type, and its geometric form:

* `TauCeti.IsDoubling.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow`: for a doubling measure
  on a Borel space, an a.e. strongly measurable `f` and every ball `B`, the set of `x ∈ B` with
  `‖f x - f_B‖ > N · 2 D³ (1 + D²) ‖f‖_{BMO}` has measure at most `2⁻ᴺ μ(B)`.
* `TauCeti.setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge`: on a `D`-doubling space with
  `bmoSeminorm f μ ≤ M`, for `y ∈ B(x₀, r₀)` and `r₀ / 4 ≤ r ≤ 2 r₀`, the mean deviation of `f`
  on `B(y, r)` from `f_{B(x₀, r₀)}` is at most `D³ (1 + D²) M`.
* `TauCeti.exists_radius_setLAverage_gt_and_forall_le`: on a `D`-doubling space with
  `bmoSeminorm f μ ≤ M`, at a point `y ∈ B(x₀, r₀)` where some ball `B(y, r)` with
  `r ∈ (0, 2 r₀]` exceeds a threshold `β ≥ D³ (1 + D²) M`, there exists `r ∈ (0, r₀ / 4)` where
  the mean deviation on `B(y, r)` exceeds `β` while on `B(y, r')` it is at most `β` for every
  `2 r ≤ r' ≤ 2 r₀`.
* `TauCeti.exists_vitali_ball_cover_mul_tsum_measure_le`: on a `D`-doubling space with
  measurable opens and a locally finite measure `μ` positive on nonempty opens, if the mean
  oscillation of `f` on `B(x₀, 2 r₀)` is at most `M`, then any subset `E' ⊆ B(x₀, r₀)` with
  positive stopping radii `rfun y ∈ (0, r₀]` where the mean deviation from `f_{B(x₀, r₀)}` is at
  least `β` admits a countable subfamily `u ⊆ E'` with pairwise-disjoint balls `ball y (rfun y)`
  whose `4`-enlargements cover `E'` and satisfy
  `β * ∑' y : u, μ (ball y (rfun y)) ≤ D (1 + D) M * μ (ball x₀ r₀)`.

The induction follows the dyadic one in `TauCeti.MeasureTheory.Integral.JohnNirenberg`, with a
Vitali covering by balls in place of the Calderón–Zygmund cubes.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
* S. M. Buckley, *Inequalities of John–Nirenberg type in doubling spaces*, J. Anal. Math. **79**
  (1999), 215–240.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X} {D : ℝ≥0}

/-- On a `D`-doubling space, if `bmoSeminorm f μ ≤ M`, then for `y ∈ B(x₀, r₀)` and
`r₀ / 4 ≤ r ≤ 2 r₀`, the mean deviation of `f` from `f_{B(x₀, r₀)}` on `B(y, r)` is at most
`D³ (1 + D²) M`. -/
theorem setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge (hD : IsDoubling μ D) {f : X → F}
    {M : ℝ≥0∞} {x₀ y : X} {r₀ r : ℝ} (hfM : bmoSeminorm f μ ≤ M) (hy : y ∈ ball x₀ r₀)
    (hr1 : r₀ / 4 ≤ r) (hr2 : r ≤ 2 * r₀) :
    ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by
  have hμr : μ (ball y (2 * r₀)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball y r) :=
    (measure_mono (ball_subset_ball (by linarith))).trans (hD.measure_ball_two_pow_mul_le y r 3)
  by_cases htop : μ (ball y (2 * r₀)) = ∞
  · have hrtop : μ (ball y r) = ∞ := by
      by_contra h
      exact ENNReal.mul_ne_top (by simp) h (top_le_iff.1 (htop ▸ hμr))
    simp [setLAverage_eq, hrtop]
  have hsub₀₂ : ball x₀ r₀ ⊆ ball y (2 * r₀) := fun z hz ↦ by
    rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z x₀ y, dist_comm x₀ y]
  have hsub₂₄ : ball y (2 * r₀) ⊆ ball x₀ (2 ^ 2 * r₀) := fun z hz ↦ by
    rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z y x₀]
  have hB₂ : ⨍⁻ z in ball y (2 * r₀), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
      (1 + (D : ℝ≥0∞) ^ 2) * M :=
    (setLAverage_enorm_sub_setAverage_le_of_subset hsub₀₂
      ((measure_mono hsub₂₄).trans (hD.measure_ball_two_pow_mul_le x₀ r₀ 2))).trans <|
      mul_le_mul_right
        ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y (2 * r₀)).trans hfM) _
  calc ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ
      ≤ μ (ball y (2 * r₀)) / μ (ball y r) *
          ⨍⁻ z in ball y (2 * r₀), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (ball_subset_ball hr2) htop
    _ ≤ (D : ℝ≥0∞) ^ 3 * ((1 + (D : ℝ≥0∞) ^ 2) * M) :=
        mul_le_mul' (ENNReal.div_le_of_le_mul hμr) hB₂
    _ = (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by ring

/-- On a `D`-doubling space, if `bmoSeminorm f μ ≤ M` and `D³ (1 + D²) M ≤ β`, then at a point
`y ∈ B(x₀, r₀)` where `⨍⁻_{B(y, r)} ‖f - f_{B(x₀, r₀)}‖ₑ > β` for some `r ∈ (0, 2 r₀]`, there
exists `r ∈ (0, r₀ / 4)` where the average over `B(y, r)` exceeds `β` while on `B(y, r')` it is
at most `β` for every `2 r ≤ r' ≤ 2 r₀`. -/
theorem exists_radius_setLAverage_gt_and_forall_le (hD : IsDoubling μ D) {f : X → F}
    {M β : ℝ≥0∞} {x₀ y : X} {r₀ : ℝ} (hfM : bmoSeminorm f μ ≤ M)
    (hβ : (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M ≤ β) (hy : y ∈ ball x₀ r₀)
    (hSne : {r ∈ Ioc 0 (2 * r₀) | β <
      ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ}.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ r < r₀ / 4 ∧
      β < ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ∧
      ∀ r', 2 * r ≤ r' → r' ≤ 2 * r₀ →
        ⨍⁻ z in ball y r', ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤ β := by
  have hge : ∀ r, r₀ / 4 ≤ r → r ≤ 2 * r₀ →
      ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤ β := fun r hr1 hr2 ↦
    (setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge hD hfM hy hr1 hr2).trans hβ
  have hne : ∃ r, 0 < r ∧ r ≤ r₀ / 4 ∧
      β < ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ := by
    obtain ⟨r, ⟨hr0, hr2⟩, hgt⟩ := hSne
    refine ⟨r, hr0, ?_, hgt⟩
    by_contra! hlt
    exact hgt.not_ge (hge r hlt.le hr2)
  obtain ⟨r, ⟨hr0, hrle, hgt⟩, hstop⟩ :=
    Real.exists_lt_and_forall_mul_le one_lt_two hne (fun r hr1 hr2 ↦ hge r hr1.le hr2)
  have hrlt : r < r₀ / 4 := hrle.lt_of_ne fun h ↦
    hgt.not_ge (hge r h.ge (by linarith))
  exact ⟨r, hr0, hrlt, hgt, hstop⟩

/-- On a `D`-doubling space (`IsDoubling μ D`) with measurable opens and a locally finite
measure `μ` positive on nonempty opens, suppose the mean oscillation of `f` on `B(x₀, 2 r₀)` is
at most `M` (in particular, this holds whenever `bmoSeminorm f μ ≤ M` by
`setLAverage_enorm_sub_setAverage_le_bmoSeminorm`). Given a subset `E' ⊆ B(x₀, r₀)` with positive
stopping radii `0 < rfun y ≤ r₀` where the mean deviation from `f_{B(x₀, r₀)}` is at least `β`,
there exists a countable subfamily `u ⊆ E'` with pairwise-disjoint balls `ball y (rfun y)` whose
`4`-enlargements cover `E'` and satisfy
`β * ∑' y : u, μ (ball y (rfun y)) ≤ D (1 + D) M * μ (ball x₀ r₀)`. -/
theorem exists_vitali_ball_cover_mul_tsum_measure_le [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F}
    {M β : ℝ≥0∞} {x₀ : X} {r₀ : ℝ}
    (hfM : ⨍⁻ z in ball x₀ (2 * r₀), ‖f z - ⨍ w in ball x₀ (2 * r₀), f w ∂μ‖ₑ ∂μ ≤ M)
    {E' : Set X} (hE'B : E' ⊆ ball x₀ r₀) {rfun : X → ℝ} (hpos : ∀ y ∈ E', 0 < rfun y)
    (hle : ∀ y ∈ E', rfun y ≤ r₀)
    (hβ : ∀ y ∈ E', β ≤ ⨍⁻ z in ball y (rfun y), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ) :
    ∃ u ⊆ E', u.Countable ∧ (u.PairwiseDisjoint fun y ↦ ball y (rfun y)) ∧
      E' ⊆ ⋃ y ∈ u, ball y (4 * rfun y) ∧
      β * ∑' y : u, μ (ball (y : X) (rfun y)) ≤
        (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by
  by_cases hr₀ : 0 < r₀
  · set c₀ := ⨍ w in ball x₀ r₀, f w ∂μ
    obtain ⟨u, huE', hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      E' id rfun r₀ hle 4 (by norm_num)
    have hE'sub : E' ⊆ ⋃ y ∈ u, ball y (4 * rfun y) := fun x hx ↦ by
      obtain ⟨y, hy, hsub⟩ := hcov x hx
      exact mem_biUnion hy (hsub (mem_ball_self (hpos x hx)))
    have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
    have hcount : u.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun y hy ↦ ⟨y, mem_ball_self (hpos y (huE' hy))⟩)
    refine ⟨u, huE', hcount, hdisj, hE'sub, ?_⟩
    calc β * ∑' y : u, μ (ball (y : X) (rfun y))
        = ∑' y : u, β * μ (ball (y : X) (rfun y)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' y : u, ∫⁻ z in ball (y : X) (rfun y), ‖f z - c₀‖ₑ ∂μ := tsum_le_tsum fun y ↦
            mul_measure_le_setLIntegral_of_le_setLAverage (hβ y (huE' y.property))
      _ = ∫⁻ z in ⋃ y ∈ u, ball y (rfun y), ‖f z - c₀‖ₑ ∂μ :=
            (lintegral_biUnion hcount (fun _ _ ↦ measurableSet_ball) hdisj _).symm
      _ ≤ ∫⁻ z in ball x₀ (2 * r₀), ‖f z - c₀‖ₑ ∂μ := lintegral_mono_set (iUnion₂_subset fun y hy ↦
            ball_subset_ball' (by linarith [mem_ball.1 (hE'B (huE' hy)), hle y (huE' hy)]))
      _ = μ (ball x₀ (2 * r₀)) * ⨍⁻ z in ball x₀ (2 * r₀), ‖f z - c₀‖ₑ ∂μ :=
            (measure_mul_setLAverage _ (hD.measure_ball_ne_top _ _)).symm
      _ ≤ (D * μ (ball x₀ r₀)) * ((1 + (D : ℝ≥0∞)) * M) := mul_le_mul'
            (hD.measure_ball_two_mul_le x₀ r₀) ((setLAverage_enorm_sub_setAverage_le_of_subset
              (ball_subset_ball (by linarith)) (hD.measure_ball_two_mul_le x₀ r₀)).trans
              (mul_le_mul_right hfM _))
      _ = (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by ring
  · have hE' : E' = ∅ := subset_empty_iff.1 (hE'B.trans (by simp [ball_eq_empty.2 (not_lt.1 hr₀)]))
    exact ⟨∅, by simp [hE']⟩

/-- **One Vitali step.** Let `μ` be doubling with constant `D ≥ 1`, let `f` have nonzero BMO
seminorm, and let `β = 2 D³ (1 + D²) ‖f‖_{BMO}` be finite. Almost all points of `B = B(x₀, r₀)`
where `‖f - f_B‖ > β` are covered by countably many balls of total measure at most `μ(B) / 2`, on
each of which the mean deviation of `f` from `f_B` is at most `β`. -/
private theorem exists_ball_cover_tsum_measure_le_half [BorelSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (hD1 : 1 ≤ D) {f : X → F}
    (hf : AEStronglyMeasurable f μ) (h0 : bmoSeminorm f μ ≠ 0) {β : ℝ≥0∞} (hβtop : β ≠ ∞)
    (hβ : β = 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ)
    (x₀ : X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (u : Set X) (ρ : X → ℝ), u.Countable ∧
      ∑' y : u, μ (ball (y : X) (ρ y)) ≤ 2⁻¹ * μ (ball x₀ r₀) ∧
      (∀ y ∈ u, ⨍⁻ z in ball y (ρ y), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤ β) ∧
      ∀ᵐ x ∂μ, x ∈ ball x₀ r₀ → β < ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ →
        x ∈ ⋃ y ∈ u, ball y (ρ y) := by
  -- Stopping radii at the points where some average of `‖f - f_B‖` exceeds `β`; a Vitali cover.
  have hex (y : X) (hy : y ∈ {y ∈ ball x₀ r₀ | {r ∈ Ioc 0 (2 * r₀) |
      β < ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ}.Nonempty}) :=
    exists_radius_setLAverage_gt_and_forall_le hD le_rfl (by
      rw [hβ, mul_assoc 2, mul_assoc 2]; exact le_mul_of_one_le_left' one_le_two) hy.1 hy.2
  choose! ρ hpos hlt hgt hstop using hex
  obtain ⟨u, huE, hu, -, hcov, hsum⟩ := exists_vitali_ball_cover_mul_tsum_measure_le hD
    (setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ (2 * r₀)) (sep_subset _ _) hpos
    (fun y hy ↦ by linarith [hlt y hy]) fun y hy ↦ (hgt y hy).le
  refine ⟨u, fun y ↦ 4 * ρ y, hu, ?_, fun y hy ↦ hstop y (huE hy) _
    (by linarith [hpos y (huE hy)]) (by linarith [hlt y (huE hy)]), ?_⟩
  · refine (ENNReal.mul_le_mul_iff_right (a := β) (by
      rw [hβ]; simp [h0, (zero_lt_one.trans_le hD1).ne']) hβtop).1 ?_
    have h4 (y : u) : μ (ball (y : X) (4 * ρ y)) ≤ (D : ℝ≥0∞) ^ 2 * μ (ball (y : X) (ρ y)) := by
      simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using hD.measure_ball_two_pow_mul_le y (ρ y) 2
    calc β * ∑' y : u, μ (ball (y : X) (4 * ρ y))
        ≤ (D : ℝ≥0∞) ^ 2 * (β * ∑' y : u, μ (ball (y : X) (ρ y))) :=
          (mul_le_mul_right (tsum_le_tsum h4) β).trans_eq <| by
            rw [ENNReal.tsum_mul_left, mul_left_comm]
      _ ≤ (D : ℝ≥0∞) ^ 2 * (D * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ * μ (ball x₀ r₀)) := by
          refine mul_le_mul_right (hsum.trans ?_) _
          gcongr; exact le_self_pow₀ (ENNReal.one_le_coe_iff.2 hD1) two_ne_zero
      _ = 2 * 2⁻¹ * ((D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ * μ (ball x₀ r₀)) := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]; ring
      _ = β * (2⁻¹ * μ (ball x₀ r₀)) := by rw [hβ]; ring
  -- Lebesgue differentiation of the bounded function `min ‖f - f_B‖ (β + 1)`.
  have := secondCountableTopology_of_isDoubling hD
  have := isUnifLocDoublingMeasure_of_isDoubling hD
  have := μ.isLocallyFiniteMeasure_smul (c := β + 1) (by finiteness)
  have := Measure.isLocallyFiniteMeasure_of_le ((withDensity_mono (μ := μ) (.of_forall fun y ↦
    min_le_right ‖f y - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ (β + 1))).trans (withDensity_const _).le)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball μ
    (f := fun y ↦ min ‖f y - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ (β + 1))
    ((hf.sub aestronglyMeasurable_const).eNorm.min aemeasurable_const)] with x hx hxB hxβ
  obtain ⟨r, hr, hr₂⟩ := ((hx.eventually (lt_mem_nhds
    (lt_min hxβ (ENNReal.lt_add_right hβtop one_ne_zero)))).and
      (Ioc_mem_nhdsGT (by positivity : 0 < 2 * r₀))).exists
  exact hcov ⟨hxB, r, hr₂, hr.trans_le (setLAverage_mono_ae _ (.of_forall fun _ ↦ min_le_left _ _))⟩

/-- The geometric decay for a locally finite, open-positive doubling measure with constant `D ≥ 1`
and a nonzero BMO seminorm. -/
private theorem measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow_aux [BorelSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (hD1 : 1 ≤ D) {f : X → F}
    (hf : AEStronglyMeasurable f μ) (h0 : bmoSeminorm f μ ≠ 0) {β : ℝ≥0∞}
    (hβ : β = 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ)
    (x₀ : X) (r₀ : ℝ) (N : ℕ) :
    μ {x ∈ ball x₀ r₀ | N * β < ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ} ≤
      2⁻¹ ^ N * μ (ball x₀ r₀) := by
  induction N generalizing x₀ r₀ with
  | zero => exact (measure_mono (sep_subset _ _)).trans (by simp)
  | succ N ih =>
    rcases le_or_gt r₀ 0 with hr₀ | hr₀
    · simp [ball_eq_empty.2 hr₀]
    rw [Nat.cast_succ, add_one_mul]
    rcases eq_or_ne β ∞ with hβtop | hβtop
    · simp [hβtop]
    obtain ⟨u, ρ, hu, hsum, havg, hcov⟩ :=
      exists_ball_cover_tsum_measure_le_half hD hD1 hf h0 hβtop hβ x₀ hr₀
    set E := {x ∈ ball x₀ r₀ | N * β + β < ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ}
    have hshift (y : u) : μ (E ∩ ball (y : X) (ρ y)) ≤ 2⁻¹ ^ N * μ (ball (y : X) (ρ y)) := by
      refine le_trans ?_ (ih y (ρ y))
      by_cases hF : CompleteSpace F
      · exact measure_inter_le_measure_setOf_lt_enorm_sub_setAverage (hD.measure_ball_ne_top _ _)
          hf.restrict (fun z hz ↦ hz.1.2) (havg y y.property)
      -- If `F` is not complete, then every average is zero by convention.
      refine measure_mono fun z hz ↦ ⟨hz.2, ?_⟩
      simpa only [average_of_not_completeSpace hF] using
        le_self_add.trans_lt hz.1.2
    have hE : E ≤ᵐ[μ] ⋃ y ∈ u, E ∩ ball y (ρ y) := by
      filter_upwards [hcov] with x hx hxE
      rw [← inter_iUnion₂]
      exact ⟨hxE, hx hxE.1 (le_add_self.trans_lt hxE.2)⟩
    calc μ E ≤ ∑' y : u, μ (E ∩ ball (y : X) (ρ y)) :=
          (measure_mono_ae hE).trans (measure_biUnion_le μ hu _)
      _ ≤ ∑' y : u, 2⁻¹ ^ N * μ (ball (y : X) (ρ y)) := tsum_le_tsum hshift
      _ ≤ 2⁻¹ ^ (N + 1) * μ (ball x₀ r₀) := by
          rw [ENNReal.tsum_mul_left, pow_succ, mul_assoc]; exact mul_le_mul_right hsum _

/-- **The John–Nirenberg inequality on doubling spaces, geometric form.** Let `μ` be a doubling
measure with constant `D` on a pseudometric Borel space, and let `f` be a.e. strongly measurable
with values in a real normed space. For every ball `B` and every `N`, the set of `x ∈ B` with
`‖f x - f_B‖ > N · 2 D³ (1 + D²) ‖f‖_{BMO}` has measure at most `2⁻ᴺ μ(B)`. -/
theorem IsDoubling.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow [BorelSpace X]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) (x₀ : X) (r₀ : ℝ) (N : ℕ) :
    μ {x ∈ ball x₀ r₀ | N * (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ) <
      ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ} ≤ 2⁻¹ ^ N * μ (ball x₀ r₀) := by
  rcases eq_or_ne (μ (ball x₀ r₀)) 0 with hB0 | hB0
  · exact (measure_mono (sep_subset _ _)).trans (by simp [hB0])
  rcases eq_or_ne (μ (ball x₀ r₀)) ∞ with hBtop | hBtop
  · simp [hBtop, ENNReal.mul_top]
  have hr₀ : 0 < r₀ := not_le.1 fun h ↦ hB0 (by simp [ball_eq_empty.2 h])
  -- By doubling, one ball of finite positive measure makes `μ` locally finite and open-positive.
  have hμ : μ ≠ 0 := fun h ↦ hB0 (by simp [h])
  have := hD.isLocallyFiniteMeasure_of_measure_ball_ne_top hr₀ hBtop
  have := hD.isOpenPosMeasure hμ
  rcases eq_or_ne (bmoSeminorm f μ) 0 with h0 | h0
  · have hae := ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero hf.restrict
      hBtop (le_antisymm (h0 ▸ setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ r₀) zero_le)
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hae] with x hx hxS
    exact hxS.2.not_ge (by simp [hx hxS.1])
  exact measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow_aux hD (hD.one_le hμ) hf h0 rfl x₀ r₀ N

end TauCeti
