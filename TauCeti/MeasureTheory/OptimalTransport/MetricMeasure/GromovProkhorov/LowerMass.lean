/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence

/-!
# Gromov–Hausdorff control under a lower mass bound

A lower bound on the mass of every ball prevents parts of a carrier from disappearing in
Gromov–Prokhorov distance. At scale `r`, if each ball has mass greater than `δ` and the
Gromov–Prokhorov distance is less than `δ`, the Gromov–Hausdorff distance is at most `r + δ`.
-/

public section

open MeasureTheory Set Metric GromovHausdorff
open scoped ENNReal

namespace TauCeti

private theorem exists_cross_le_of_ball_mass
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hmatch : ∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, f x y < ENNReal.ofReal δ} +
      ENNReal.ofReal δ) (x : X) (hmass : ENNReal.ofReal δ < μ (ball x r)) :
    ∃ y, f x y ≤ ENNReal.ofReal (r + δ) := by
  have h := hmass.trans_le (hmatch _ measurableSet_ball)
  have hn : ({y | ∃ a ∈ ball x r, f a y < ENNReal.ofReal δ} : Set Y).Nonempty := by
    by_contra! he
    rw [he, measure_empty, zero_add] at h
    exact h.false
  obtain ⟨y, a, ha, hay⟩ := hn
  refine ⟨y, (hf.le_edist_add_left x a y).trans ?_⟩
  rw [ENNReal.ofReal_add hr hδ, edist_dist]
  exact add_le_add (ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact (mem_ball.1 ha).le)) hay.le

/-- If all radius-`r` balls on both carriers have mass greater than `δ`, Gromov–Prokhorov
distance less than `δ` forces Gromov–Hausdorff distance at most `r + δ`. -/
theorem ghDist_le_of_gromovProkhorovEDist_lt_of_ball_mass
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hμ : ∀ x, ENNReal.ofReal δ < μ (ball x r)) (hν : ∀ y, ENNReal.ofReal δ < ν (ball y r))
    (h : gromovProkhorovEDist μ ν < ENNReal.ofReal δ) : ghDist X Y ≤ r + δ := by
  obtain ⟨f, hf, h₁, h₂⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt h
  have hX x := exists_cross_le_of_ball_mass hf hr hδ h₁ x (hμ x)
  have hY y := exists_cross_le_of_ball_mass hf.swap hr hδ h₂ y (hν y)
  let C := {p : X × Y | f p.1 p.2 ≤ ENNReal.ofReal (r + δ)}
  have hC : IsCorrespondence C := isCorrespondence_iff.2 ⟨hX, hY⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, h₀⟩ := hX x₀
  have hfin (x : X) (y : Y) : f x y ≠ ∞ :=
    hf.ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₀) (edist_ne_top _ _) (edist_ne_top _ _)
  let := hf.pseudoEMetricSpace
  let : PseudoMetricSpace (X ⊕ Y) := PseudoEMetricSpace.toPseudoMetricSpace (by
    rintro (x | y) (x' | y')
    · rw [hf.pseudoEMetricSpace_edist_inl_inl]
      exact edist_ne_top x x'
    · rw [hf.pseudoEMetricSpace_edist_inl_inr]
      exact hfin x y'
    · rw [hf.pseudoEMetricSpace_edist_inr_inl]
      exact hfin x' y
    · rw [hf.pseudoEMetricSpace_edist_inr_inr]
      exact edist_ne_top y y')
  have hL : Isometry (Sum.inl : X → X ⊕ Y) := hf.pseudoEMetricSpace_edist_inl_inl
  have hR : Isometry (Sum.inr : Y → X ⊕ Y) := hf.pseudoEMetricSpace_edist_inr_inr
  have hcross {p : X × Y} (hp : p ∈ C) :
      dist (Sum.inl p.1 : X ⊕ Y) (Sum.inr p.2) ≤ r + δ := by
    rw [dist_edist, hf.pseudoEMetricSpace_edist_inl_inr]
    exact (ENNReal.toReal_le_toReal (hfin _ _) ENNReal.ofReal_ne_top).2 hp |>.trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hr hδ))
  have hd : distortion C ≤ ENNReal.ofReal (2 * (r + δ)) := by
    refine distortion_le_iff.2 fun u hu v hv ↦ ENNReal.ofReal_le_ofReal ?_
    have ht := dist_dist_dist_le (Sum.inl u.1 : X ⊕ Y) (Sum.inl v.1) (Sum.inr u.2) (Sum.inr v.2)
    rw [hL.dist_eq, hR.dist_eq, Real.dist_eq] at ht
    linarith [hcross hu, hcross hv]
  have hb := (ENNReal.toReal_le_toReal (distortion_ne_top C) ENNReal.ofReal_ne_top).2 hd
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  linarith [ghDist_le_toReal_distortion_div_two hC]

end TauCeti
