/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Ball-comparison, stopping-radius, and Vitali covering lemmas for John–Nirenberg

Let `(X, μ)` be a pseudometric space equipped with a doubling measure `μ` with doubling constant
`D` (`TauCeti.IsDoubling μ D`), and let `f : X → F` be a function into a real normed space `F`.

This file provides the ball-comparison, stopping-radius, Vitali covering, and level-shift lemmas
for the John–Nirenberg inequality on spaces of homogeneous type:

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
* `TauCeti.measure_inter_le_measure_setOf_lt_enorm_sub_setAverage`: for a complete normed space
  `F`, a finite-measure set `s`, an a.e. strongly measurable `f` on `s` with mean deviation
  `⨍⁻ z in s, ‖f z - c₀‖ₑ ∂μ ≤ β`, and `E'` whose intersection `E' ∩ s` lies in the strict
  superlevel set `{z | α + β < ‖f z - c₀‖ₑ}`, we have
  `μ (E' ∩ s) ≤ μ {z ∈ s | α < ‖f z - f_s‖ₑ}`.
* `TauCeti.measure_inter_ball_two_pow_mul_le_of_isDoubling`: specializing the level-shift
  comparison to a ball `B(y, 2 ^ k * r)` under a locally finite `D`-doubling measure `μ`, if
  `f` is a.e. strongly measurable on `B(y, 2 ^ k * r)` with mean deviation
  `⨍⁻ z in B(y, 2 ^ k * r), ‖f z - c₀‖ₑ ∂μ ≤ β`, `E' ∩ B(y, 2 ^ k * r)` lies in the strict
  `α + β` superlevel set `{z | α + β < ‖f z - c₀‖ₑ}`, and the centered `α` superlevel set
  satisfies `μ {z ∈ B(y, 2 ^ k * r) | α < ‖f z - f_{B(y, 2 ^ k * r)}‖ₑ} ≤ C * μ (B(y, 2 ^ k * r))`,
  then `μ (E' ∩ B(y, 2 ^ k * r)) ≤ C * D ^ k * μ (B(y, r))`.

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

omit [PseudoMetricSpace X] in
/-- Level-shift measure comparison on an arbitrary finite-measure set `s`: for a complete normed
space `F`, an a.e. strongly measurable `f` on `s` with `⨍⁻ z in s, ‖f z - c₀‖ₑ ∂μ ≤ β`, and a
set `E'` whose intersection `E' ∩ s` lies in the strict superlevel set
`{z | α + β < ‖f z - c₀‖ₑ}`, we have
`μ (E' ∩ s) ≤ μ {z ∈ s | α < ‖f z - ⨍ w in s, f w ∂μ‖ₑ}`. -/
theorem measure_inter_le_measure_setOf_lt_enorm_sub_setAverage [CompleteSpace F]
    {s : Set X} (hs : μ s ≠ ∞) {f : X → F} (hf : AEStronglyMeasurable f (μ.restrict s))
    {α β : ℝ≥0∞} {c₀ : F} {E' : Set X} (hE' : ∀ z ∈ E' ∩ s, α + β < ‖f z - c₀‖ₑ)
    (hle : ⨍⁻ z in s, ‖f z - c₀‖ₑ ∂μ ≤ β) :
    μ (E' ∩ s) ≤ μ {z ∈ s | α < ‖f z - ⨍ w in s, f w ∂μ‖ₑ} := by
  rcases eq_or_ne (μ s) 0 with h0 | hpos
  · exact (measure_mono inter_subset_right).trans (by simp [h0])
  have hdrift : ‖(⨍ w in s, f w ∂μ) - c₀‖ₑ ≤ β :=
    (enorm_setAverage_sub_le_setLAverage hf hpos hs c₀).trans hle
  exact measure_mono fun z hz ↦
    ⟨hz.2, lt_of_add_lt_add_right <| (hE' z hz).trans_le <|
      (eNorm_sub_le_eNorm_sub_add_eNorm_sub (f z) (⨍ w in s, f w ∂μ) c₀).trans
        (add_le_add_right hdrift _)⟩

/-- Single-ball level-shift step for the John–Nirenberg induction on a `D`-doubling space: for a
complete normed space `F`, a locally finite `D`-doubling measure `μ`, and an a.e. strongly
measurable `f` on `B(y, 2 ^ k * r)` with mean deviation
`⨍⁻ z in B(y, 2 ^ k * r), ‖f z - c₀‖ₑ ∂μ ≤ β`, if `E' ∩ B(y, 2 ^ k * r)` lies in the strict
superlevel set `{z | α + β < ‖f z - c₀‖ₑ}` and the centered `α` superlevel set satisfies
`μ {z ∈ B(y, 2 ^ k * r) | α < ‖f z - f_{B(y, 2 ^ k * r)}‖ₑ} ≤ C * μ (B(y, 2 ^ k * r))`, then
`μ (E' ∩ B(y, 2 ^ k * r)) ≤ C * D ^ k * μ (B(y, r))`. -/
theorem measure_inter_ball_two_pow_mul_le_of_isDoubling [CompleteSpace F]
    [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {f : X → F} {k : ℕ} {y : X} {r : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict (ball y (2 ^ k * r)))) {α β C : ℝ≥0∞} {c₀ : F}
    {E' : Set X} (hE' : ∀ z ∈ E' ∩ ball y (2 ^ k * r), α + β < ‖f z - c₀‖ₑ)
    (hle : ⨍⁻ z in ball y (2 ^ k * r), ‖f z - c₀‖ₑ ∂μ ≤ β)
    (hIH : μ {z ∈ ball y (2 ^ k * r) |
      α < ‖f z - ⨍ w in ball y (2 ^ k * r), f w ∂μ‖ₑ} ≤ C * μ (ball y (2 ^ k * r))) :
    μ (E' ∩ ball y (2 ^ k * r)) ≤ C * (D : ℝ≥0∞) ^ k * μ (ball y r) := calc
  μ (E' ∩ ball y (2 ^ k * r))
      ≤ μ {z ∈ ball y (2 ^ k * r) | α < ‖f z - ⨍ w in ball y (2 ^ k * r), f w ∂μ‖ₑ} :=
        measure_inter_le_measure_setOf_lt_enorm_sub_setAverage
          (hD.measure_ball_ne_top _ _) hf hE' hle
  _ ≤ C * μ (ball y (2 ^ k * r)) := hIH
  _ ≤ C * ((D : ℝ≥0∞) ^ k * μ (ball y r)) := by
        gcongr
        exact hD.measure_ball_two_pow_mul_le y r k
  _ = C * (D : ℝ≥0∞) ^ k * μ (ball y r) := by ring

end TauCeti
