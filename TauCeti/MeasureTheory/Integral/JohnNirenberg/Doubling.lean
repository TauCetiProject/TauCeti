/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.Average

/-!
# Ball-comparison and stopping-radius lemmas for John–Nirenberg on doubling spaces

Let `(X, μ)` be a pseudometric space equipped with a doubling measure `μ` with doubling constant
`D` (`TauCeti.IsDoubling μ D`), and let `f : X → F` be a function into a real normed space `F`
with `bmoSeminorm f μ ≤ M`.

This file provides the ball-comparison and stopping-radius lemmas for the John–Nirenberg
inequality on spaces of homogeneous type:

* `TauCeti.setLAverage_enorm_sub_setAverage_ball_le_of_measure_le`: for nested balls
  `B(x, s) ⊆ B(y, r)` with `μ(B(y, r)) ≤ C μ(B(x, s))`, the mean deviation of `f` on `B(y, r)`
  from `f_{B(x, s)}` is at most `(1 + C) M`.
* `TauCeti.setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge`: on a doubling space, for
  `y ∈ B(x₀, r₀)` and `r₀ / 3 ≤ r ≤ 2 r₀`, the mean deviation of `f` on `B(y, r)` from
  `f_{B(x₀, r₀)}` is at most `D³ (1 + D²) M`.
* `TauCeti.exists_radius_setLAverage_gt_and_four_mul_le`: at a point `y ∈ B(x₀, r₀)` where some
  ball `B(y, r)` with `r ∈ (0, 2 r₀]` exceeds a threshold `β ≥ D³ (1 + D²) M`, there exists
  `r ∈ (0, r₀ / 3)` where the mean deviation on `B(y, r)` exceeds `β` while on `B(y, 4 r)` it
  is at most `β`.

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

/-- If `B(x, s) ⊆ B(y, r)` with `μ(B(y, r)) ≤ C μ(B(x, s))` and `bmoSeminorm f μ ≤ M`, then the
mean deviation of `f` on `B(y, r)` from its average over `B(x, s)` is at most `(1 + C) M`. -/
theorem setLAverage_enorm_sub_setAverage_ball_le_of_measure_le {f : X → F} {x y : X} {s r : ℝ}
    {C M : ℝ≥0∞} (hsub : ball x s ⊆ ball y r) (hC : μ (ball y r) ≤ C * μ (ball x s))
    (hfM : bmoSeminorm f μ ≤ M) :
    ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x s, f w ∂μ‖ₑ ∂μ ≤ (1 + C) * M := by
  by_cases hμr : μ (ball y r) = ∞
  · simp [setLAverage_eq, hμr]
  rcases eq_or_ne (μ (ball x s)) 0 with h0 | h0
  · have h'0 : μ (ball y r) = 0 := nonpos_iff_eq_zero.1 (by simpa [h0] using hC)
    simp [Measure.restrict_eq_zero.2 h'0]
  have h'0 : μ (ball y r) ≠ 0 := fun h ↦ h0 (measure_mono_null hsub h)
  have hosc : ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball y r, f w ∂μ‖ₑ ∂μ ≤ M :=
    (setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y r).trans hfM
  have hdrift : ‖(⨍ w in ball y r, f w ∂μ) - ⨍ w in ball x s, f w ∂μ‖ₑ ≤ C * M := by
    by_cases hF : CompleteSpace F
    · by_cases hfi : IntegrableOn f (ball x s) μ
      · rw [eNorm_sub_rev]
        exact (enorm_setAverage_sub_le_of_subset hsub h0 hμr hfi.aestronglyMeasurable _).trans
          (mul_le_mul' (ENNReal.div_le_of_le_mul hC) hosc)
      · have hfi' : ¬ IntegrableOn f (ball y r) μ := fun h ↦ hfi (h.mono_set hsub)
        simp [average_undef hfi, average_undef hfi']
    · simp [average_of_not_completeSpace hF]
  calc ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x s, f w ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ z in ball y r, (‖f z - ⨍ w in ball y r, f w ∂μ‖ₑ +
          ‖(⨍ w in ball y r, f w ∂μ) - ⨍ w in ball x s, f w ∂μ‖ₑ) ∂μ :=
        laverage_mono_ae (.of_forall fun z ↦ eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _)
    _ = (⨍⁻ z in ball y r, ‖f z - ⨍ w in ball y r, f w ∂μ‖ₑ ∂μ) +
          ‖(⨍ w in ball y r, f w ∂μ) - ⨍ w in ball x s, f w ∂μ‖ₑ :=
        setLAverage_add_const h'0 hμr _ _
    _ ≤ M + C * M := add_le_add hosc hdrift
    _ = (1 + C) * M := by ring

/-- On a doubling space, for `y ∈ B(x₀, r₀)` and `r₀ / 3 ≤ r ≤ 2 r₀`, the mean deviation of `f`
from `f_{B(x₀, r₀)}` on `B(y, r)` is at most `D³ (1 + D²) M`. -/
theorem setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge (hD : IsDoubling μ D) {f : X → F}
    {M : ℝ≥0∞} {x₀ y : X} {r₀ r : ℝ} (hfM : bmoSeminorm f μ ≤ M) (hy : y ∈ ball x₀ r₀)
    (hr1 : r₀ / 3 ≤ r) (hr2 : r ≤ 2 * r₀) :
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
  have hB₂ := setLAverage_enorm_sub_setAverage_ball_le_of_measure_le hsub₀₂
    ((measure_mono hsub₂₄).trans (hD.measure_ball_two_pow_mul_le x₀ r₀ 2)) hfM
  calc ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ
      ≤ μ (ball y (2 * r₀)) / μ (ball y r) *
          ⨍⁻ z in ball y (2 * r₀), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (ball_subset_ball hr2) htop
    _ ≤ (D : ℝ≥0∞) ^ 3 * ((1 + (D : ℝ≥0∞) ^ 2) * M) :=
        mul_le_mul' (ENNReal.div_le_of_le_mul hμr) hB₂
    _ = (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by ring

/-- At a point `y ∈ B(x₀, r₀)` where `⨍⁻_{B(y, r)} ‖f - f_{B(x₀, r₀)}‖ₑ > β` for some
`r ∈ (0, 2 r₀]` with `D³ (1 + D²) M ≤ β`, there exists `r ∈ (0, r₀ / 3)` where the average over
`B(y, r)` exceeds `β` while on `B(y, 4 r)` it is at most `β`. -/
theorem exists_radius_setLAverage_gt_and_four_mul_le (hD : IsDoubling μ D) {f : X → F}
    {M β : ℝ≥0∞} {x₀ y : X} {r₀ : ℝ} (hfM : bmoSeminorm f μ ≤ M)
    (hβ : (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M ≤ β) (hy : y ∈ ball x₀ r₀)
    (hSne : {r ∈ Ioc 0 (2 * r₀) | β <
      ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ}.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ r < r₀ / 3 ∧
      β < ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ∧
      ⨍⁻ z in ball y (4 * r), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤ β := by
  set S := {r ∈ Ioc 0 (2 * r₀) | β < ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ}
  have hSub : ∀ r ∈ S, r < r₀ / 3 := fun r hr ↦ by
    by_contra! hge
    exact (hr.2.trans_le
      (setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge hD hfM hy hge hr.1.2)).not_ge hβ
  have hSbdd : BddAbove S := ⟨r₀ / 3, fun r hr ↦ (hSub r hr).le⟩
  have hρpos : 0 < sSup S := by
    obtain ⟨r, hr⟩ := hSne
    exact hr.1.1.trans_le (le_csSup hSbdd hr)
  obtain ⟨r, hrS, hrr⟩ := exists_lt_of_lt_csSup hSne (half_lt_self hρpos)
  refine ⟨r, hrS.1.1, hSub r hrS, hrS.2, ?_⟩
  by_contra! hgt
  have h4le : 4 * r ≤ sSup S :=
    le_csSup hSbdd ⟨⟨by linarith [hrS.1.1], by linarith [hrS.1.1, hSub r hrS]⟩, hgt⟩
  linarith

end TauCeti
