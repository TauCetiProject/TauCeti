/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.SupportComparison
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter

/-!
# Examples: whole carriers against supports

On the two points `0` and `1` of the line, let the mass of `1` tend to `0` without vanishing. The
classes converge in the Gromov–Hausdorff–Prokhorov space, but the point `1` leaves the support in
the limit, so there is no measured Gromov–Hausdorff convergence on supports. In every common space
the supports stay at Hausdorff distance at least `1 / 2`, and this value is attained.

Conversely, a constant sequence of one-point spaces converges on supports to the unit interval with
the point mass at `0`, but not in the Gromov–Hausdorff–Prokhorov space.
-/

open MeasureTheory Set Filter Topology Metric GromovHausdorff TauCeti
open scoped ENNReal unitInterval

/-- On the two points `p₀ = 0` and `p₁ = 1`, if the mass `t n > 0` of `p₁` tends to `0`, the classes
converge to the class of the point mass at `p₀`, but there is no convergence on supports. -/
example {t : ℕ → ℝ≥0∞} (h0 : ∀ n, t n ≠ 0) (h1 : ∀ n, t n < 1) (ht : Tendsto t atTop (𝓝 0)) :
    let p₀ : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
    let p₁ : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
    let μ (n : ℕ) : ProbabilityMeasure ({0, 1} : Set ℝ) := .convexComb
      (tsub_add_cancel_of_le (h1 n).le) (diracProba p₀) (diracProba p₁)
    Tendsto (fun n ↦ toGHPSpace _ (μ n)) atTop (𝓝 (toGHPSpace _ (diracProba p₀))) ∧
      ¬ TendstoMeasuredGHOnSupports μ (diracProba p₀) := by
  intro p₀ p₁ μ
  have hne : p₁ ≠ p₀ := by simp [p₀, p₁]
  constructor
  · refine tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht (fun _ ↦ zero_le) fun n ↦ ?_
    have hπ := (isCoupling_dirac_dirac p₀ p₀).smul_add_smul_left (isCoupling_dirac_dirac p₁ p₀)
      (tsub_add_cancel_of_le (h1 n).le)
    have h := (ghpEDist_le_levyProkhorovEDist _ _).trans
      hπ.levyProkhorovEDist_le_measure_compl_diagonal
    simpa [μ, hne] using h
  · intro h
    have hfull (n : ℕ) : (μ n : Measure ({0, 1} : Set ℝ)).support = univ := by
      simp only [μ, ProbabilityMeasure.toMeasure_convexComb, diracProba_toMeasure,
        Measure.support_add, Measure.support_smul_measure _ _ (tsub_pos_of_lt (h1 n)).ne',
        Measure.support_smul_measure _ _ (h0 n), Measure.support_dirac]
      ext ⟨x, hx⟩
      simpa [p₀, p₁, or_comm] using hx
    have h2 := h.support_eq_univ tendsto_const_nhds (Frequently.of_forall hfull)
    have h3 : p₁ ∈ (diracProba p₀ : Measure ({0, 1} : Set ℝ)).support := h2 ▸ mem_univ _
    exact hne (by simpa using h3)

/-- In every common space, two points at distance `1` are at Hausdorff distance at least `1 / 2`
from any single point. -/
example {W : Type*} [MetricSpace W] {φ : ({0, 1} : Set ℝ) → W} (hφ : Isometry φ) (w : W) :
    1 / 2 ≤ hausdorffDist (range φ) {w} := by
  have h := ghDist_le_hausdorffDist hφ (isometry_subsingleton (f := fun _ : Unit ↦ w))
  rw [ghDist_eq_diam_div_two_of_subsingleton, range_const, ← isometry_subtypeVal.diam_range,
    Subtype.range_coe, diam_pair] at h
  simpa using h

/-- The bound `1 / 2` is attained on the line, by the midpoint. -/
example : hausdorffDist (range ((↑) : ({0, 1} : Set ℝ) → ℝ)) {1 / 2} ≤ 1 / 2 := by
  refine hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
  · rintro _ ⟨⟨x, rfl | rfl⟩, rfl⟩ <;> exact ⟨1 / 2, rfl, by norm_num [Real.dist_eq]⟩
  · rintro _ rfl
    exact ⟨0, ⟨⟨0, by simp⟩, rfl⟩, by norm_num [Real.dist_eq]⟩

/-- A constant sequence of one-point spaces converges on supports to the unit interval with the
point mass at `0`, but its classes do not converge to the class of that space. -/
example :
    TendstoMeasuredGHOnSupports (fun _ ↦ diracProba ()) (diracProba (0 : I)) ∧
      ¬ Tendsto (fun _ : ℕ ↦ toGHPSpace Unit (diracProba ())) atTop
        (𝓝 (toGHPSpace I (diracProba 0))) := by
  refine ⟨tendstoMeasuredGHOnSupports_diracProba _ _, fun h ↦ ?_⟩
  obtain ⟨e, -⟩ : ∃ e : Unit ≃ᵢ I, e () = 0 := by simpa using h
  exact zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm (1 : I))))
