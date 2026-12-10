/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Realization
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff control under a lower mass bound

If every open radius-`r` ball in both carriers has mass greater than `δ` and their
Gromov–Prokhorov distance is less than `δ`, one gluing controls the pushed measures and
places each carrier within `r + δ` of the other. On nonempty compact metric spaces this bounds
the Gromov–Hausdorff distance of the full carriers at the chosen scale.

The witness uses `exists_isMetricCoupling_of_gromovProkhorovEDist_lt`. Its two covering
bounds control the Hausdorff term in `ghpCost`. The real-valued GH estimate uses
`exists_compact_realization` and Mathlib's `GromovHausdorff.ghDist_le_hausdorffDist`.

## References

* S. Athreya, W. Löhr and A. Winter, *The gap between Gromov-vague and Gromov–Hausdorff-vague
  topology*, Theorem 6.1, [doi:10.1016/j.spa.2016.02.009](https://doi.org/10.1016/j.spa.2016.02.009).
  Their theorem characterizes convergence using a lower mass bound across scales. We derive the
  finite-scale estimate here from the coupling inequalities.
* A. Greven, P. Pfaffelhuber and A. Winter, *Convergence in distribution of random metric
  measure spaces*, [arXiv:math/0609801](https://arxiv.org/abs/math/0609801), for the
  Gromov–Prokhorov metric.
-/

public section

open MeasureTheory Set Metric GromovHausdorff
open scoped ENNReal

namespace TauCeti

private theorem exists_cross_le_of_ball_mass
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    {r δ : ℝ} (hmatch : ∀ A, MeasurableSet A →
      μ A ≤ ν {y | ∃ x ∈ A, f x y < ENNReal.ofReal δ} + ENNReal.ofReal δ)
    (x : X) (hmass : ENNReal.ofReal δ < μ (ball x r)) :
    ∃ y, f x y ≤ ENNReal.ofReal (r + δ) := by
  have h := hmass.trans_le (hmatch _ measurableSet_ball)
  obtain ⟨y, a, ha, hay⟩ := nonempty_of_measure_ne_zero (show
      ν {y | ∃ a ∈ ball x r, f a y < ENNReal.ofReal δ} ≠ 0 from fun hz ↦ by
        rw [hz, zero_add] at h
        exact h.false)
  refine ⟨y, (hf.le_edist_add_left x a y).trans ?_⟩
  have hr := (nonempty_ball.mp ⟨a, ha⟩).le
  have hδ := (ENNReal.ofReal_pos.mp (bot_le.trans_lt hay)).le
  rw [ENNReal.ofReal_add hr hδ, edist_dist]
  exact add_le_add (ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact (mem_ball.1 ha).le)) hay.le

section

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {r δ : ℝ}

/-- One gluing realizes the Prokhorov bound and covers both full carriers at scale `r + δ`
when each open radius-`r` ball has mass greater than `δ`. -/
theorem exists_isMetricCoupling_of_gromovProkhorovEDist_lt_of_ball_mass
    (h : gromovProkhorovEDist μ ν < ENNReal.ofReal δ)
    (hμ : ∀ x, ENNReal.ofReal δ < μ (ball x r)) (hν : ∀ y, ENNReal.ofReal δ < ν (ball y r)) :
    ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f),
      (∀ x, ∃ y, f x y ≤ ENNReal.ofReal (r + δ)) ∧
      (∀ y, ∃ x, f x y ≤ ENNReal.ofReal (r + δ)) ∧
      (letI := hf.pseudoEMetricSpace
       levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) ≤ ENNReal.ofReal δ) := by
  obtain ⟨f, hf, h₁, h₂⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt h
  exact ⟨f, hf, fun x ↦ exists_cross_le_of_ball_mass hf h₁ x (hμ x),
    fun y ↦ exists_cross_le_of_ball_mass hf.swap h₂ y (hν y),
    levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling hf h₁ h₂⟩

/-- The measured GH cost of one gluing is bounded by the sum of its carrier and measure bounds. -/
theorem exists_ghpCost_le_of_gromovProkhorovEDist_lt_of_ball_mass
    (h : gromovProkhorovEDist μ ν < ENNReal.ofReal δ)
    (hμ : ∀ x, ENNReal.ofReal δ < μ (ball x r)) (hν : ∀ y, ENNReal.ofReal δ < ν (ball y r)) :
    ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f),
      ghpCost hf μ ν ≤ ENNReal.ofReal (r + δ) + ENNReal.ofReal δ := by
  obtain ⟨f, hf, hX, hY, hP⟩ :=
    exists_isMetricCoupling_of_gromovProkhorovEDist_lt_of_ball_mass h hμ hν
  refine ⟨f, hf, ?_⟩
  rw [ghpCost_def, hf.hausdorffEDist_range_inl_inr]
  exact add_le_add (max_le (iSup_le fun x ↦ (iInf_le _ (hX x).choose).trans (hX x).choose_spec)
    (iSup_le fun y ↦ (iInf_le _ (hY y).choose).trans (hY y).choose_spec)) hP

end

/-- On nonempty compact metric spaces, if the GP distance is less than `δ` and each open
radius-`r` ball in each full carrier has mass greater than `δ`, then GH distance is at most
`r + δ`. -/
theorem ghDist_le_of_gromovProkhorovEDist_lt_of_ball_mass
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {r δ : ℝ} (h : gromovProkhorovEDist μ ν < ENNReal.ofReal δ)
    (hμ : ∀ x, ENNReal.ofReal δ < μ (ball x r)) (hν : ∀ y, ENNReal.ofReal δ < ν (ball y r)) :
    ghDist X Y ≤ r + δ := by
  obtain ⟨f, hf, hX, hY, _⟩ :=
    exists_isMetricCoupling_of_gromovProkhorovEDist_lt_of_ball_mass h hμ hν
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, h₀⟩ := hX x₀
  have hfin x y := (hf.ne_top_iff (x := x) (y := y) (edist_ne_top x₀ x) (edist_ne_top y₀ y)).2
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₀)
  obtain ⟨W, _, _, _, _, T, S, hT, hS, hcross, _⟩ := exists_compact_realization hf hfin μ ν
  have hr := nonempty_ball.mp (nonempty_of_measure_ne_zero (bot_le.trans_lt (hμ x₀)).ne')
  have hp := add_nonneg hr.le (ENNReal.ofReal_pos.mp (bot_le.trans_lt h)).le
  refine (ghDist_le_hausdorffDist hT hS).trans (hausdorffDist_le_of_mem_dist hp ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hX x
    exact ⟨S y, mem_range_self y, (edist_le_ofReal hp).mp ((hcross x y).trans_le hy)⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hY y
    exact ⟨T x, mem_range_self x, dist_comm (S y) (T x) ▸
      (edist_le_ofReal hp).mp ((hcross x y).trans_le hx)⟩


/-- Two sufficiently heavy atoms must both be close to a singleton in any admissible coupling. -/
theorem le_gromovProkhorovEDist_dirac_of_two_atoms {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) (x z : X)
    {r : ℝ≥0∞} (hx : r ≤ μ {x}) (hz : r ≤ μ {z}) (hd : r + r ≤ edist x z) :
    r ≤ gromovProkhorovEDist μ (Measure.dirac ()) := by
  by_contra! h
  obtain ⟨δ, hδ, hδr⟩ := exists_between h
  obtain ⟨f, hf, hA, -⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt hδ
  have within (a : X) (ha : r ≤ μ {a}) : f a () < δ := by
    by_contra! hn
    have hempty : {y : Unit | ∃ b ∈ ({a} : Set X), f b y < δ} = ∅ := by
      ext y
      cases y
      simp [hn.not_gt]
    have he := hA {a} (measurableSet_singleton a)
    rw [hempty, measure_empty, zero_add] at he
    exact hδr.not_ge (ha.trans he)
  exact (hf.edist_left_le x z ()).not_gt <|
    (ENNReal.add_lt_add (within x hx) (within z hz)).trans_le <|
    (add_le_add hδr.le hδr.le).trans hd

end TauCeti
