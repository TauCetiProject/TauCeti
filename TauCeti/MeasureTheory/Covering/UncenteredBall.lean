/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
-- Proof-only: a finite subfamily of a countable cover already covers up to a small measure.
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Vitali covers by balls that need not be centred at the points they cover

Let `X` be a second-countable pseudometric space with its Borel `σ`-algebra, and let `μ` be a
locally finite, uniformly locally doubling measure on `X`. Let `closedBall (c i) (r i)` be a family
of balls in `X` and `s` a set, not assumed measurable, every point of which lies in balls of the
family of arbitrarily small positive radius, at any position inside the ball. Then countably many
disjoint balls of the family cover `μ`-almost all of `s`, and if `s` has finite measure, finitely
many disjoint balls cover `s` up to a set of arbitrarily small measure. More generally it is enough
that every point of `s` lies in the dilates `closedBall (c i) (K * r i)` of balls of arbitrarily
small positive radius, for a fixed `K`.

Mathlib's `Vitali.exists_disjoint_covering_ae` attaches a set of the family to a point and compares
it with balls about that point. For `X` and `μ` as above, Mathlib's Vitali family
`IsUnifLocDoublingMeasure.vitaliFamily μ K` contains, at `x`, every closed ball `closedBall c r`
with `0 < r` and `dist x c ≤ K * r`. This file states the resulting covering theorems for indexed
families of closed balls. If the spheres bounding the balls of positive radius in the family are
null, the closed balls can be taken disjoint while the open balls cover. This applies to an additive
Haar measure on a finite-dimensional real normed space, for which all spheres of positive radius are
null.

The finite form is used to compare a function on `ℝ` with its derivative: the intervals on which an
increment of the function is under control form a fine cover, and finitely many disjoint ones carry
all but a small part of the measure. For intervals given by their endpoints see
`TauCeti.Real.exists_finset_disjoint_Icc_volume_sdiff_Ioo_lt`.

## Main results

In the first three results, `μ` is a locally finite, uniformly locally doubling measure on a
second-countable pseudometric Borel space.

* `MeasureTheory.Measure.exists_disjoint_closedBall_covering_ae`: countably many disjoint closed
  balls cover almost all of `s`.
* `MeasureTheory.Measure.exists_finset_disjoint_closedBall_measure_sdiff_lt`: finitely many
  disjoint closed balls cover a set of finite measure up to measure less than `ε`.
* `MeasureTheory.Measure.exists_finset_disjoint_closedBall_measure_sdiff_ball_lt`: if the spheres of
  positive radius in the family are null, the open balls of a finite family of disjoint closed balls
  cover a set of finite measure up to measure less than `ε`.
* `MeasureTheory.Measure.exists_finset_disjoint_closedBall_addHaar_sdiff_ball_lt`: the previous
  statement for an additive Haar measure on a finite-dimensional real normed space, where the
  spheres are null automatically.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, §5.5.
-/

public section

open Metric Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι X : Type*} {t : Set ι} {c : ι → X} {r : ι → ℝ} {s : Set X} {ε : ℝ≥0∞}

section IsUnifLocDoublingMeasure

variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ]

/-- **Vitali covering theorem for uncentred closed balls.** Let `μ` be a locally finite, uniformly
locally doubling measure on a second-countable pseudometric Borel space. Suppose that every point of
a set `s`, not assumed measurable, lies in `closedBall (c i) (K * r i)` for indices `i ∈ t` with
arbitrarily small `r i > 0`. Then countably many pairwise disjoint balls `closedBall (c i) (r i)`,
`i ∈ t`, cover `μ`-almost all of `s`. -/
theorem exists_disjoint_closedBall_covering_ae (K : ℝ)
    (hf : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, 0 < r i ∧ r i ≤ δ ∧ x ∈ closedBall (c i) (K * r i)) :
    ∃ u ⊆ t, u.Countable ∧ u.PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      μ (s \ ⋃ i ∈ u, closedBall (c i) (r i)) = 0 := by
  -- The balls of the family attached to `x` form a fine subfamily of Mathlib's Vitali family.
  have hfine : (IsUnifLocDoublingMeasure.vitaliFamily μ K).FineSubfamilyOn
      (fun _ ↦ (fun i ↦ closedBall (c i) (r i)) '' t) s := by
    intro x hx δ hδ
    have hK : 0 < |K| + 1 := by positivity
    obtain ⟨i, hit, hri, hrδ, hxi⟩ := hf x hx (δ / (|K| + 1)) (by positivity)
    refine ⟨closedBall (c i) (r i),
      ⟨IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul μ
        (mem_closedBall.1 hxi) hri, mem_image_of_mem _ hit⟩, closedBall_subset_closedBall' ?_⟩
    rw [mem_closedBall, dist_comm] at hxi
    rw [le_div_iff₀ hK] at hrδ
    nlinarith [le_abs_self K]
  -- Choose for every selected ball an index in `t`.
  choose g hgt hg using fun p : hfine.index ↦ hfine.covering_mem p.property
  replace hg (p : hfine.index) : closedBall (c (g p)) (r (g p)) = hfine.covering p := hg p
  have : Countable hfine.index := hfine.index_countable.to_subtype
  refine ⟨range g, range_subset_iff.2 hgt, countable_range g,
    Pairwise.range_pairwise fun p q hpq ↦ ?_, ?_⟩
  · simpa only [Function.onFun, hg] using hfine.covering_disjoint_subtype hpq
  · simpa only [biUnion_range, hg, iUnion_coe_set] using hfine.measure_sdiff_biUnion

/-- **Vitali covering theorem for uncentred closed balls, finite form.** Let `μ` be a locally
finite, uniformly locally doubling measure on a second-countable pseudometric Borel space. Suppose
that every point of a set `s` of finite measure, not assumed measurable, lies in
`closedBall (c i) (K * r i)` for indices `i ∈ t` with arbitrarily small `r i > 0`. Then for every
`ε ≠ 0`, finitely many pairwise disjoint balls `closedBall (c i) (r i)`, `i ∈ t`, cover `s` up to a
set of measure less than `ε`. -/
theorem exists_finset_disjoint_closedBall_measure_sdiff_lt (K : ℝ) (hs : μ s ≠ ∞) (hε : ε ≠ 0)
    (hf : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, 0 < r i ∧ r i ≤ δ ∧ x ∈ closedBall (c i) (K * r i)) :
    ∃ F : Finset ι, ↑F ⊆ t ∧ (F : Set ι).PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      μ (s \ ⋃ i ∈ F, closedBall (c i) (r i)) < ε := by
  obtain ⟨u, hut, huc, hud, hu⟩ := μ.exists_disjoint_closedBall_covering_ae K hf
  obtain ⟨F, hFu, hF⟩ := exists_finset_measure_sdiff_biUnion_lt huc
    (fun _ _ ↦ measurableSet_closedBall.nullMeasurableSet) hs (hu.trans_lt hε.bot_lt)
  exact ⟨F, hFu.trans hut, hud.subset hFu, hF⟩

/-- **Vitali covering theorem for uncentred open balls, finite form.** Let `μ` be a locally finite,
uniformly locally doubling measure on a second-countable pseudometric Borel space. Suppose that
every point of a set `s` of finite measure, not assumed measurable, lies in
`closedBall (c i) (K * r i)` for indices `i ∈ t` with arbitrarily small `r i > 0`, and that the
spheres `sphere (c i) (r i)` with `i ∈ t` and `r i > 0` are null. Then for every `ε ≠ 0` there are
finitely many `i ∈ t` for which the closed balls `closedBall (c i) (r i)` are pairwise disjoint and
the open balls `ball (c i) (r i)` cover `s` up to a set of measure less than `ε`. -/
theorem exists_finset_disjoint_closedBall_measure_sdiff_ball_lt (K : ℝ) (hs : μ s ≠ ∞) (hε : ε ≠ 0)
    (hsphere : ∀ i ∈ t, 0 < r i → μ (sphere (c i) (r i)) = 0)
    (hf : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, 0 < r i ∧ r i ≤ δ ∧ x ∈ closedBall (c i) (K * r i)) :
    ∃ F : Finset ι, ↑F ⊆ t ∧ (F : Set ι).PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      μ (s \ ⋃ i ∈ F, ball (c i) (r i)) < ε := by
  -- Select closed balls of positive radius: they agree with the open balls up to null sets.
  obtain ⟨F, hFt, hFd, hF⟩ :=
    μ.exists_finset_disjoint_closedBall_measure_sdiff_lt (t := {i ∈ t | 0 < r i}) K hs hε
      fun x hx δ hδ ↦
        let ⟨i, hit, hri, h⟩ := hf x hx δ hδ
        ⟨i, ⟨hit, hri⟩, hri, h⟩
  have hball (i : ι) (hi : i ∈ (F : Set ι)) : closedBall (c i) (r i) =ᵐ[μ] ball (c i) (r i) := by
    rw [← ball_union_sphere]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (hsphere i (hFt hi).1 (hFt hi).2))
  have hae : (s \ ⋃ i ∈ F, closedBall (c i) (r i) : Set X) =ᵐ[μ] s \ ⋃ i ∈ F, ball (c i) (r i) :=
    ae_eq_set_sdiff .rfl (ae_eq_set_biUnion F.countable_toSet hball)
  exact ⟨F, fun i hi ↦ (hFt hi).1, hFd, (measure_congr hae).symm.trans_lt hF⟩

end IsUnifLocDoublingMeasure

section IsAddHaarMeasure

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

/-- **Vitali covering theorem for uncentred open balls and Haar measure, finite form.** Let `μ` be
an additive Haar measure on a finite-dimensional real normed space. Suppose that every point of a
set `s` of finite measure, not assumed measurable, lies in `closedBall (c i) (K * r i)` for indices
`i ∈ t` with arbitrarily small `r i > 0`; with `K = 1` this holds if it lies in the balls
`ball (c i) (r i)` themselves. Then for every `ε ≠ 0` there are finitely many `i ∈ t` for which the
closed balls `closedBall (c i) (r i)` are pairwise disjoint and the open balls `ball (c i) (r i)`
cover `s` up to a set of measure less than `ε`. -/
theorem exists_finset_disjoint_closedBall_addHaar_sdiff_ball_lt (K : ℝ) (hs : μ s ≠ ∞) (hε : ε ≠ 0)
    (hf : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, 0 < r i ∧ r i ≤ δ ∧ x ∈ closedBall (c i) (K * r i)) :
    ∃ F : Finset ι, ↑F ⊆ t ∧ (F : Set ι).PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      μ (s \ ⋃ i ∈ F, ball (c i) (r i)) < ε :=
  μ.exists_finset_disjoint_closedBall_measure_sdiff_ball_lt K hs hε
    (fun i _ hri ↦ addHaar_sphere_of_ne_zero μ (c i) hri.ne') hf

end IsAddHaarMeasure

end MeasureTheory.Measure
