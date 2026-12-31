/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Translation-invariant measures on infinite-dimensional spaces

On an infinite-dimensional normed space over a complete nontrivially normed field, every ball of
positive radius contains infinitely many disjoint translates of a smaller ball. So it has infinite
measure for every translation-invariant measure that is positive on nonempty open sets, such as an
additive Haar measure (`MeasureTheory.Measure.measure_ball_eq_top_of_not_finiteDimensional`).
-/

public section

open Metric Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- On an infinite-dimensional normed space over a complete nontrivially normed field, balls of
positive radius have infinite measure for every translation-invariant measure that is positive on
nonempty open sets, in particular for every additive Haar measure. -/
theorem measure_ball_eq_top_of_not_finiteDimensional {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure]
    (hE : ¬FiniteDimensional 𝕜 E) (x : E) {r : ℝ} (hr : 0 < r) : μ (ball x r) = ∞ := by
  -- Scale a bounded sequence of points at mutual distance at least `1` into the ball.
  obtain ⟨R, f, hR, hfR, hf⟩ := exists_seq_norm_le_one_le_norm_sub hE
  obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt 𝕜 (r := r / (R + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hc
  have hsub (n : ℕ) : ball (x + c • f n) (‖c‖ / 2) ⊆ ball x r := by
    refine ball_subset_ball' ?_
    rw [dist_self_add_left, norm_smul]
    nlinarith [hfR n]
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ ball (x + c • f n) (‖c‖ / 2)) := by
    refine fun m n hmn ↦ ball_disjoint_ball ?_
    rw [add_halves, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul]
    exact le_mul_of_one_le_right hc0.le (hf hmn)
  have hcenter (y : E) : μ (ball y (‖c‖ / 2)) = μ (ball 0 (‖c‖ / 2)) := by
    -- Translations are a.e. measurable: otherwise `μ`, its own image, would be a Dirac mass.
    have hy : AEMeasurable (y + ·) μ := by
      by_contra h
      obtain ⟨p, hp⟩ : ∃ p, μ = dirac p := ⟨_, (map_add_left_eq_self μ y).symm.trans
        (map_of_not_aemeasurable_of_ne_zero h (NeZero.ne μ))⟩
      have : Nontrivial E := not_subsingleton_iff_nontrivial.1 fun _ ↦ hE inferInstance
      refine isOpen_compl_singleton.measure_ne_zero μ (exists_ne p) ?_
      simp [hp, dirac_apply' _ isOpen_compl_singleton.measurableSet]
    conv_lhs => rw [← map_add_left_eq_self μ y]
    rw [map_apply_of_aemeasurable hy measurableSet_ball, preimage_add_ball, sub_self]
  refine top_unique ?_
  calc ∞ = ∑' _ : ℕ, μ (ball 0 (‖c‖ / 2)) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (measure_ball_pos μ 0 (half_pos hc0)).ne').symm
    _ = μ (⋃ n, ball (x + c • f n) (‖c‖ / 2)) := by
        rw [measure_iUnion hdisj fun _ ↦ measurableSet_ball]
        simp_rw [hcenter]
    _ ≤ μ (ball x r) := measure_mono (iUnion_subset hsub)

end MeasureTheory.Measure
