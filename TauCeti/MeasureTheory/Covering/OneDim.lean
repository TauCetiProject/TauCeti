/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Covering.UncenteredBall
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# Vitali covers of subsets of the real line by intervals

A family of nondegenerate closed intervals `[cᵢ, dᵢ]` (in either orientation) covers a set
`s ⊆ ℝ` in the sense of Vitali, with each interval attached at its endpoint `cᵢ`, when every
point of `s` is the endpoint `cᵢ` of intervals of the family of arbitrarily small length.
`TauCeti.Real.volume_le_of_vitali_uIcc_cover` bounds the outer Lebesgue measure of `s` by any
bound on the total length of the finite pairwise disjoint subfamilies.

This is the form in which the Vitali covering theorem enters the theory of the
Henstock–Kurzweil integral: an interval attached at `cᵢ` is subordinate to a gauge at the tag
`cᵢ` as soon as it is short enough, and a disjoint finite subfamily is then a tagged
prepartition, to which the Saks–Henstock lemma applies.

The points covered need not be endpoints. If every point of a set `s` of finite outer measure lies
in intervals `[aᵢ, bᵢ]` of the family of arbitrarily small length, then finitely many disjoint
intervals of the family cover `s` up to an arbitrarily small measure, already with their interiors
(`TauCeti.Real.exists_finset_disjoint_Icc_volume_sdiff_Ioo_lt`). This is the selection used for
the increments of an absolutely continuous function.

Covering by the closed balls centered at the points, which are closed intervals, also shows that a
measure on `ℝ` dominated on every open interval by a locally finite measure `ν` is dominated by `ν`
(`MeasureTheory.Measure.le_of_forall_measure_Ioo_le`).

Lebesgue's density theorem on the line says that almost every point `x` of an arbitrary set `s` is
approached by `s` in the following sense: for each `ε > 0`, every `y` near `x` has points of `s`
on both sides at distance at most `ε |y - x|` (`Set.ae_eventually_nonempty_inter_Icc`).

## Implementation notes

The proof of `TauCeti.Real.volume_le_of_vitali_uIcc_cover` applies Mathlib's
`Vitali.exists_disjoint_covering_ae` with centers `cᵢ` and radii `|dᵢ - cᵢ|`: the interval
`[cᵢ, dᵢ]` lies in the closed ball of that radius about `cᵢ`, whose threefold enlargement has six
times its length. For intervals containing the point anywhere, the selection is
`MeasureTheory.Measure.exists_finset_disjoint_closedBall_addHaar_sdiff_ball_lt` for the balls about
the midpoints. The comparison of measures applies Mathlib's
`VitaliFamily.measure_le_of_frequently_le` to the Besicovitch Vitali family of closed balls.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, §5.5, and the proof of
  Theorem 5.7.10, p. 358.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace TauCeti.Real

/-- **The Vitali covering theorem for intervals on the real line.** Let `t` index nondegenerate
closed intervals `uIcc (c i) (d i)` such that every point `x ∈ s` is the endpoint `c i` of
intervals of the family of arbitrarily small length. If every finite subfamily of pairwise disjoint
intervals has total length at most `L`, then the outer Lebesgue measure of `s` is at most `L`. -/
theorem volume_le_of_vitali_uIcc_cover {ι : Type*} {s : Set ℝ} {t : Set ι} {c d : ι → ℝ}
    {L : ℝ≥0∞} (hne : ∀ i ∈ t, c i ≠ d i)
    (hfine : ∀ x ∈ s, ∀ ε > (0 : ℝ), ∃ i ∈ t, c i = x ∧ |d i - c i| ≤ ε)
    (hsum : ∀ u : Finset ι, ↑u ⊆ t → (u : Set ι).PairwiseDisjoint (fun i ↦ uIcc (c i) (d i)) →
      ∑ i ∈ u, ENNReal.ofReal |d i - c i| ≤ L) :
    volume s ≤ L := by
  obtain ⟨u, hut, huc, hud, hnull⟩ := Vitali.exists_disjoint_covering_ae volume s t 6
    (fun i ↦ |d i - c i|) c (fun i ↦ uIcc (c i) (d i))
    (fun i _ z hz ↦ by
      rw [mem_closedBall, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc hz)
    (fun i _ ↦ by
      rw [Real.volume_closedBall, Real.volume_interval, ← mul_assoc,
        ENNReal.ofReal_mul (by norm_num)]
      norm_num)
    (fun i hi ↦ by simpa [uIcc, eq_comm] using hne i hi)
    (fun _ _ ↦ isClosed_uIcc)
    (fun x hx ε hε ↦ (hfine x hx ε hε).imp fun i hi ↦ ⟨hi.1, hi.2.2, hi.2.1⟩)
  set U := ⋃ i ∈ u, uIcc (c i) (d i)
  calc volume s ≤ volume (s \ U) + volume U :=
        (measure_mono (subset_sdiff_union s U)).trans (measure_union_le _ _)
    _ = volume U := by rw [hnull, zero_add]
    _ ≤ ∑' i : u, volume (uIcc (c i) (d i)) := measure_biUnion_le volume huc _
    _ = ∑' i : u, ENNReal.ofReal |d i - c i| := by simp only [Real.volume_interval]
    _ ≤ L := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      have hFu : (F.map (Function.Embedding.subtype (· ∈ u)) : Set ι) ⊆ u := by
        intro i hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact j.property
      simpa only [Finset.sum_map, Function.Embedding.subtype_apply] using
        hsum _ (hFu.trans hut) (hud.subset hFu)

/-- **Finite disjoint selection from a Vitali cover by intervals.** Suppose that every point of a
set `s` of finite outer measure lies in intervals `[a i, b i]`, `i ∈ t`, of arbitrarily small
positive length, at any position. Then for every `ε ≠ 0` there are finitely many `i ∈ t` for which
the closed intervals `[a i, b i]` are pairwise disjoint and the open intervals `(a i, b i)` cover
`s` up to a set of measure less than `ε`. -/
theorem exists_finset_disjoint_Icc_volume_sdiff_Ioo_lt {ι : Type*} {s : Set ℝ} {t : Set ι}
    {a b : ι → ℝ} {ε : ℝ≥0∞} (hs : volume s ≠ ∞) (hε : ε ≠ 0)
    (hfine : ∀ x ∈ s, ∀ δ > (0 : ℝ), ∃ i ∈ t, a i < b i ∧ b i - a i ≤ δ ∧ x ∈ Icc (a i) (b i)) :
    ∃ F : Finset ι, ↑F ⊆ t ∧ (F : Set ι).PairwiseDisjoint (fun i ↦ Icc (a i) (b i)) ∧
      volume (s \ ⋃ i ∈ F, Ioo (a i) (b i)) < ε := by
  simp only [Real.Icc_eq_closedBall, Real.Ioo_eq_ball] at hfine ⊢
  refine volume.exists_finset_disjoint_closedBall_addHaar_sdiff_ball_lt 1 hs hε fun x hx δ hδ ↦ ?_
  obtain ⟨i, hit, hab, hδi, hxi⟩ := hfine x hx δ hδ
  exact ⟨i, hit, by linarith, by linarith, by rwa [one_mul]⟩

end TauCeti.Real

/-- **Gaps near a density point.** For almost every `x` in an arbitrary set `s` of real numbers
and every `ε > 0`, each `y` sufficiently close to `x` has points of `s` on both sides (possibly
`y` itself) at distance at most `ε |y - x|`. -/
theorem Set.ae_eventually_nonempty_inter_Icc (s : Set ℝ) :
    ∀ᵐ x, x ∈ s → ∀ ε > 0, ∀ᶠ y in 𝓝 x, (s ∩ Icc (y - ε * |y - x|) y).Nonempty ∧
      (s ∩ Icc y (y + ε * |y - x|)).Nonempty := by
  let p (x ε : ℝ) := x ∈ s → ∀ᶠ y in 𝓝 x, (s ∩ Icc (y - ε * |y - x|) y).Nonempty ∧
    (s ∩ Icc y (y + ε * |y - x|)).Nonempty
  have hmono (x : ℝ) : Monotone (p x) := by
    intro ε δ hεδ h hx
    filter_upwards [h hx] with y hy
    exact ⟨hy.1.mono (by gcongr), hy.2.mono (by gcongr)⟩
  suffices h : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x, p x ε by
    filter_upwards [TauCeti.ae_forall_gt_of_frequently_nhdsGT hmono h] with x hx hxs ε hε
    exact hx ε hε hxs
  refine (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_).frequently
  change 0 < ε at hε
  filter_upwards [ae_imp_of_ae_restrict
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume s (2 / ε + 1))] with x hx hxs
  -- The two intervals are the closed balls of radius `r y = ε |y - x| / 2` about `y ∓ r y`.
  let r (y : ℝ) : ℝ := ε * |y - x| / 2
  have hr : Tendsto r (𝓝[≠] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy ↦ ?_⟩
    · have : Continuous r := by fun_prop
      simpa [r] using (this.tendsto x).mono_left nhdsWithin_le_nhds
    · have := abs_pos.2 (sub_ne_zero.2 hy)
      exact mem_Ioi.2 (by positivity)
  have key (w : ℝ → ℝ) (hw : ∀ y, |w y - y| ≤ r y) :
      ∀ᶠ y in 𝓝[≠] x, (s ∩ closedBall (w y) (r y)).Nonempty := by
    have h := hx hxs w r hr (.of_forall fun y ↦ by
      have h₁ : (2 / ε + 1) * r y = |y - x| + r y := by simp only [r]; field_simp
      rw [mem_closedBall', Real.dist_eq, h₁]
      linarith [abs_sub_le (w y) y x, hw y])
    filter_upwards [h.eventually_ne one_ne_zero] with y hy
    exact nonempty_of_measure_ne_zero fun h0 ↦ hy (by rw [h0, ENNReal.zero_div])
  rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure]
  refine ⟨?_, by simpa using hxs⟩
  have hr0 (y : ℝ) : 0 ≤ r y := by positivity
  filter_upwards [key (fun y ↦ y - r y) fun y ↦ by simp [abs_of_nonneg (hr0 y)],
    key (fun y ↦ y + r y) fun y ↦ by simp [abs_of_nonneg (hr0 y)]] with y h₁ h₂
  have hy : ε * |y - x| = r y + r y := (add_halves _).symm
  rw [Real.closedBall_eq_Icc] at h₁ h₂
  rw [hy, ← sub_sub, ← add_assoc]
  exact ⟨by simpa using h₁, by simpa using h₂⟩

/-! ### Comparing measures on open intervals -/

namespace MeasureTheory.Measure

/-- **Comparison of measures on intervals.** A measure `ρ` on `ℝ` with `ρ (Ioo a b) ≤ ν (Ioo a b)`
for all `a` and `b`, where `ν` is locally finite, satisfies `ρ ≤ ν`. -/
theorem le_of_forall_measure_Ioo_le {ρ ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    (h : ∀ a b, ρ (Ioo a b) ≤ ν (Ioo a b)) : ρ ≤ ν := by
  have hball (x r : ℝ) : ρ (ball x r) ≤ ν (ball x r) := by
    simpa only [Real.ball_eq_Ioo] using h _ _
  -- The inequality holds on closed balls, as `ν` is continuous along the open balls decreasing
  -- to them.
  have hclosedBall (x r : ℝ) : ρ (closedBall x r) ≤ ν (closedBall x r) := by
    have ht := tendsto_measure_biInter_gt (μ := ν) (s := ball x) (a := r)
      (fun _ _ ↦ measurableSet_ball.nullMeasurableSet) (fun _ _ _ h ↦ ball_subset_ball h)
      ⟨r + 1, by linarith, measure_ball_lt_top.ne⟩
    rw [biInter_gt_ball] at ht
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun r' (hr' : r < r') ↦
      (measure_mono (closedBall_subset_ball hr')).trans (hball x r'))
  have : IsLocallyFiniteMeasure ρ :=
    ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, (hball x 1).trans_lt measure_ball_lt_top⟩⟩
  -- The closed balls of positive radius centered at a point form a Vitali family for `ρ`.
  refine le_iff'.2 fun s ↦ (Besicovitch.vitaliFamily ρ).measure_le_of_frequently_le ν
    AbsolutelyContinuous.rfl s fun x _ ↦ ?_
  refine (((Besicovitch.vitaliFamily ρ).eventually_filterAt_mem_setsAt x).mono ?_).frequently
  rintro - ⟨r, -, rfl⟩
  exact hclosedBall x r

end MeasureTheory.Measure
