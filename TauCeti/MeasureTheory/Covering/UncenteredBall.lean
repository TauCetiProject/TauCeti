/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
-- Proof-only: a finite subfamily of a countable cover already covers up to a small measure.
import TauCeti.MeasureTheory.Measure.DisjointUnion

/-!
# Vitali covers by balls that need not be centred at the points they cover

Let `closedBall (c i) (r i)` be a family of balls and `s` a set, not assumed measurable, every point
of which lies in balls of the family of arbitrarily small radius, at any position inside the ball.
Then countably many disjoint balls of the family cover almost all of `s`, and if `s` has finite
measure, finitely many disjoint balls cover `s` up to a set of arbitrarily small measure. More
generally it is enough that every point of `s` lies in the dilates `closedBall (c i) (K * r i)` of
balls of arbitrarily small radius, for a fixed `K`.

Mathlib's `Vitali.exists_disjoint_covering_ae` attaches a set of the family to a point and compares
it with balls about that point. For a uniformly locally doubling measure, Mathlib's Vitali family
`IsUnifLocDoublingMeasure.vitaliFamily μ K` contains, at `x`, every closed ball `closedBall c r`
with `dist x c ≤ K * r`. This file states the resulting covering theorems for indexed families of
closed balls, and the finite form for an additive Haar measure on a finite-dimensional real normed
space. There spheres are null, so the closed balls can be taken disjoint while the open balls
cover.

The finite form is used to compare a function on `ℝ` with its derivative: the intervals on which an
increment of the function is under control form a fine cover, and finitely many disjoint ones carry
all but a small part of the measure. For intervals given by their endpoints see
`TauCeti.Real.exists_finset_disjoint_Icc_volume_sdiff_Ioo_lt`.

## Main results

* `IsUnifLocDoublingMeasure.exists_disjoint_closedBall_covering_ae`: countably many disjoint closed
  balls cover almost all of `s`.
* `IsUnifLocDoublingMeasure.exists_finset_disjoint_closedBall_measure_sdiff_lt`: finitely many
  disjoint closed balls cover a set of finite measure up to measure less than `ε`.
* `MeasureTheory.Measure.exists_finset_disjoint_closedBall_measure_sdiff_ball_lt`: for an additive
  Haar measure, the open balls of a finite family of disjoint closed balls cover a set of finite
  measure up to measure less than `ε`.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, §5.5.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

variable {ι X : Type*} {t : Set ι} {c : ι → X} {r : ι → ℝ} {s : Set X} {ε : ℝ≥0∞}

namespace IsUnifLocDoublingMeasure

variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ]

/-- **Vitali covering theorem for uncentred closed balls.** Suppose that every point of a set `s`,
not assumed measurable, lies in `closedBall (c i) (K * r i)` for indices `i ∈ t` with arbitrarily
small `r i > 0`. For a uniformly locally doubling measure, countably many pairwise disjoint balls
`closedBall (c i) (r i)`, `i ∈ t`, then cover almost all of `s`. -/
theorem exists_disjoint_closedBall_covering_ae (K : ℝ)
    (hf : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, 0 < r i ∧ r i ≤ δ ∧ x ∈ closedBall (c i) (K * r i)) :
    ∃ u ⊆ t, u.Countable ∧ u.PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      μ (s \ ⋃ i ∈ u, closedBall (c i) (r i)) = 0 := by
  -- The balls of the family attached to `x` form a fine subfamily of Mathlib's Vitali family.
  have hfine : (vitaliFamily μ K).FineSubfamilyOn
      (fun _ ↦ (fun i ↦ closedBall (c i) (r i)) '' t) s := by
    intro x hx δ hδ
    have hK : 0 < |K| + 1 := by positivity
    obtain ⟨i, hit, hri, hrδ, hxi⟩ := hf x hx (δ / (|K| + 1)) (by positivity)
    refine ⟨closedBall (c i) (r i), ⟨closedBall_mem_vitaliFamily_of_dist_le_mul μ
      (mem_closedBall.1 hxi) hri, mem_image_of_mem _ hit⟩, closedBall_subset_closedBall' ?_⟩
    rw [mem_closedBall, dist_comm] at hxi
    rw [le_div_iff₀ hK] at hrδ
    nlinarith [le_abs_self K]
  -- Choose for every selected ball an index in `t`.
  choose g hgt hg using fun p : hfine.index ↦ hfine.covering_mem p.property
  replace hg (p : hfine.index) : closedBall (c (g p)) (r (g p)) = hfine.covering p := hg p
  have : Countable hfine.index := hfine.index_countable.to_subtype
  refine ⟨range g, range_subset_iff.2 hgt, countable_range g, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    simpa only [Function.onFun, hg] using hfine.covering_disjoint p.property q.property
      (Subtype.coe_injective.ne (ne_of_apply_ne g hpq))
  · simpa only [biUnion_range, hg, iUnion_coe_set] using hfine.measure_sdiff_biUnion

/-- **Vitali covering theorem for uncentred closed balls, finite form.** Suppose that every point
of a set `s` of finite measure, not assumed measurable, lies in `closedBall (c i) (K * r i)` for
indices `i ∈ t` with arbitrarily small `r i > 0`. For a uniformly locally doubling measure,
finitely many pairwise disjoint balls `closedBall (c i) (r i)`, `i ∈ t`, then cover `s` up to a set
of measure less than `ε`. -/
theorem exists_finset_disjoint_closedBall_measure_sdiff_lt (K : ℝ) (hs : μ s ≠ ∞) (hε : ε ≠ 0)
    (hf : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, 0 < r i ∧ r i ≤ δ ∧ x ∈ closedBall (c i) (K * r i)) :
    ∃ F : Finset ι, ↑F ⊆ t ∧ (F : Set ι).PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      μ (s \ ⋃ i ∈ F, closedBall (c i) (r i)) < ε := by
  obtain ⟨u, hut, huc, hud, hu⟩ := exists_disjoint_closedBall_covering_ae μ K hf
  obtain ⟨F, hFu, hF⟩ := exists_finset_measure_sdiff_biUnion_lt huc
    (fun _ _ ↦ measurableSet_closedBall.nullMeasurableSet) hs (hu.trans_lt hε.bot_lt)
  exact ⟨F, hFu.trans hut, hud.subset hFu, hF⟩

end IsUnifLocDoublingMeasure

namespace MeasureTheory.Measure

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

/-- **Vitali covering theorem for uncentred open balls, finite form.** Let `μ` be an additive Haar
measure on a finite-dimensional real normed space. Suppose that every point of a set `s` of finite
measure, not assumed measurable, lies in `closedBall (c i) (K * r i)` for indices `i ∈ t` with
arbitrarily small `r i > 0`; with `K = 1` this holds if it lies in the balls `ball (c i) (r i)`
themselves. Then there are finitely many `i ∈ t` for which the closed balls
`closedBall (c i) (r i)` are pairwise disjoint and the open balls `ball (c i) (r i)` cover `s` up
to a set of measure less than `ε`. -/
theorem exists_finset_disjoint_closedBall_measure_sdiff_ball_lt (K : ℝ) (hs : μ s ≠ ∞) (hε : ε ≠ 0)
    (hf : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, 0 < r i ∧ r i ≤ δ ∧ x ∈ closedBall (c i) (K * r i)) :
    ∃ F : Finset ι, ↑F ⊆ t ∧ (F : Set ι).PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      μ (s \ ⋃ i ∈ F, ball (c i) (r i)) < ε := by
  -- Select closed balls of positive radius: their boundary spheres are null.
  obtain ⟨F, hFt, hFd, hF⟩ :=
    IsUnifLocDoublingMeasure.exists_finset_disjoint_closedBall_measure_sdiff_lt
      (t := {i ∈ t | 0 < r i}) μ K hs hε fun x hx δ hδ ↦
        let ⟨i, hit, hri, h⟩ := hf x hx δ hδ
        ⟨i, ⟨hit, hri⟩, hri, h⟩
  refine ⟨F, fun i hi ↦ (hFt hi).1, hFd, lt_of_le_of_lt (measure_mono_ae ?_) hF⟩
  have hsphere : ∀ᵐ x ∂μ, ∀ i ∈ F, x ∉ sphere (c i) (r i) :=
    (Finset.eventually_all F).2 fun i hi ↦
      measure_eq_zero_iff_ae_notMem.1 (addHaar_sphere_of_ne_zero μ _ (hFt hi).2.ne')
  filter_upwards [hsphere] with x hx hxs
  refine ⟨hxs.1, fun hxF ↦ hxs.2 ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxF
  exact mem_biUnion hi ((mem_closedBall.1 hxi).lt_of_ne (hx i hi))

end MeasureTheory.Measure
