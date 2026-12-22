/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Ball-comparison and stopping-radius lemmas for John–Nirenberg on doubling spaces

Let `(X, μ)` be a pseudometric space equipped with a doubling measure `μ` with doubling constant
`D` (`TauCeti.IsDoubling μ D`), and let `f : X → F` be a function into a real normed space `F`
with `bmoSeminorm f μ ≤ M`.

This file provides the ball-comparison and stopping-radius lemmas for the John–Nirenberg
inequality on spaces of homogeneous type:

* `TauCeti.setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge`: on a `D`-doubling space with
  `bmoSeminorm f μ ≤ M`, for `y ∈ B(x₀, r₀)` and `r₀ / 4 ≤ r ≤ 2 r₀`, the mean deviation of `f`
  on `B(y, r)` from `f_{B(x₀, r₀)}` is at most `D³ (1 + D²) M`.
* `TauCeti.exists_radius_setLAverage_gt_and_forall_le`: on a `D`-doubling space with
  `bmoSeminorm f μ ≤ M`, at a point `y ∈ B(x₀, r₀)` where some ball `B(y, r)` with
  `r ∈ (0, 2 r₀]` exceeds a threshold `β ≥ D³ (1 + D²) M`, there exists `r ∈ (0, r₀ / 4)` where
  the mean deviation on `B(y, r)` exceeds `β` while on `B(y, r')` it is at most `β` for every
  `2 r ≤ r' ≤ 2 r₀`.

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

end TauCeti
