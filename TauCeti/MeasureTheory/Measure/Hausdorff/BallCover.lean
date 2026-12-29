/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Covers by small sets and balls with `d`-dimensional sum below a bound

In an extended metric space, a set `A` with `μH[d] A < c` has, for every `δ > 0`, a countable cover
by nonempty open sets of diameters less than radii `r i ≤ δ` with `∑ (r i) ^ d < c`
(`TauCeti.exists_isOpen_cover_radii_tsum_rpow_lt`). The radii are positive, unlike the diameters in
the definition of `μH[d]`, which vanish for singletons.

For a compact set finitely many of these open sets suffice. So a lower bound for the sums `∑ ρ ^ d`
over all finite covers by nonempty open sets of diameters less than `ρ`, with all `ρ` below a fixed
bound, is a lower bound for `μH[d]` (`IsCompact.le_hausdorffMeasure_of_forall_finset_cover`).

In a metric space, a compact set `A` with `μH[d] A < c` is covered, for every `δ > 0`, by finitely
many open balls of radii in `(0, δ]` whose radii have `d`-th powers summing to less than `c`
(`TauCeti.exists_finset_ball_cover_sum_rpow_lt_of_isCompact`). No covering constant is lost
in passing from the sets of small diameter in the definition of `μH[d]` to balls: each set of the
countable cover above has diameter less than its radius `r i`, so it lies in the open ball of
radius `r i` about any of its points.

## References

* H. Federer, *Geometric Measure Theory*, 2.10.2.
-/

public section

namespace TauCeti

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

/-- A set `A` with `μH[d] A < c` has, for every `δ > 0`, a countable cover by nonempty open sets
`t i` of diameter less than `r i`, for some radii `r i ≤ δ` with `∑ (r i) ^ d < c`. -/
theorem exists_isOpen_cover_radii_tsum_rpow_lt {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {A : Set X} {d : ℝ} {c : ℝ≥0∞} (hA : μH[d] A < c) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Countable ι) (t : ι → Set X) (r : ι → ℝ≥0),
      (∀ i, IsOpen (t i)) ∧ A ⊆ ⋃ i, t i ∧
        (∀ i, (t i).Nonempty ∧ ediam (t i) < r i ∧ r i ≤ δ) ∧ ∑' i, (r i : ℝ≥0∞) ^ d < c := by
  have hδ2 : (0 : ℝ≥0∞) < (δ / 2 : ℝ≥0) := ENNReal.coe_pos.2 (half_pos hδ)
  obtain ⟨t, hto, hAt, htδ, hsum⟩ := exists_isOpen_cover_tsum_ediam_rpow_lt hA hδ2
  -- enlarge the diameters of the nonempty sets to positive radii, at an arbitrarily small cost
  obtain ⟨e, he0, hesum⟩ :=
    ENNReal.exists_pos_sum_of_countable (tsub_pos_of_lt hsum).ne' ℕ
  have hlt (n : ℕ) : ediam (t n) < δ :=
    (htδ n).trans_lt (ENNReal.coe_lt_coe.2 (half_lt_self hδ))
  choose η hη0 hηδ hη using fun n =>
    ENNReal.exists_pos_forall_mem_Icc_rpow_le_add (hlt n) (ENNReal.coe_ne_zero.2 (he0 n).ne') d
  have hr (n : ℕ) : ((ediam (t n) + η n).toNNReal : ℝ≥0∞) = ediam (t n) + η n :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hηδ n))
  refine ⟨{n // (t n).Nonempty}, inferInstance, fun n => t n,
    fun n => (ediam (t n) + η n).toNNReal, fun n => hto n, fun x hx => ?_,
    fun n => ⟨n.property, ?_, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hAt hx)
    exact mem_iUnion.2 ⟨⟨n, x, hn⟩, hn⟩
  · rw [hr]
    exact ENNReal.lt_add_right (hlt n).ne_top (ENNReal.coe_ne_zero.2 (hη0 n).ne')
  · rw [← ENNReal.coe_le_coe, hr]
    exact hηδ n
  calc ∑' n : {n // (t n).Nonempty}, ((ediam (t n) + η n).toNNReal : ℝ≥0∞) ^ d
      ≤ ∑' n : {n // (t n).Nonempty}, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + e n) :=
        tsum_le_tsum fun n => by
          rw [hr, ciSup_pos n.property]
          exact hη n _ ⟨le_self_add, le_rfl⟩
    _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + e n) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun n => (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + (e n : ℝ≥0∞)
    _ = (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + ∑' n, (e n : ℝ≥0∞) := tsum_add
    _ < c := by simpa [add_comm] using lt_tsub_iff_left.1 hesum

/-- **Lower bound for the Hausdorff measure of a compact set from finite covers.** Let `K` be
compact and `r > 0`. Suppose that `c ≤ ∑ ρ ^ d` for every finite set `T` of pairs `(t, ρ)` such that
the sets `t` cover `K` and each `t` is a nonempty open set of diameter less than `ρ < r`. Then
`c ≤ μH[d] K`. The numbers `ρ` are positive even for sets of diameter `0`, so they can serve as
scales. -/
theorem _root_.IsCompact.le_hausdorffMeasure_of_forall_finset_cover {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K) {d : ℝ} {c : ℝ≥0∞} {r : ℝ≥0}
    (hr : 0 < r)
    (h : ∀ T : Finset (Set X × ℝ≥0), K ⊆ ⋃ p ∈ T, p.1 →
      (∀ p ∈ T, IsOpen p.1 ∧ p.1.Nonempty ∧ ediam p.1 < p.2 ∧ p.2 < r) →
        c ≤ ∑ p ∈ T, (p.2 : ℝ≥0∞) ^ d) : c ≤ μH[d] K := by
  classical
  by_contra! hc
  obtain ⟨ι, _, t, ρ, hto, hKt, ht, hsum⟩ :=
    exists_isOpen_cover_radii_tsum_rpow_lt hc (half_pos hr)
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover t hto hKt
  refine hsum.not_ge ((h (J.image fun i ↦ (t i, ρ i)) (by simpa using hJ) ?_).trans ?_)
  · simp only [Finset.forall_mem_image]
    exact fun i _ ↦ ⟨hto i, (ht i).1, (ht i).2.1, (ht i).2.2.trans_lt (half_lt_self hr)⟩
  · exact (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le).trans (sum_le_tsum _)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Finite covers by small balls with `d`-dimensional sum below a bound.** A compact set `A`
with `μH[d] A < c` is covered, for every `δ > 0`, by finitely many open balls `ball x ρ`, indexed
by a finite set `T` of pairs `(x, ρ)`, with `0 < ρ ≤ δ` and `∑ ρ ^ d < c`. -/
theorem exists_finset_ball_cover_sum_rpow_lt_of_isCompact {A : Set X} (hA : IsCompact A)
    {d : ℝ} {c : ℝ≥0∞} (hAc : μH[d] A < c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset (X × ℝ), (∀ p ∈ T, 0 < p.2 ∧ p.2 ≤ δ) ∧
      A ⊆ ⋃ p ∈ T, ball p.1 p.2 ∧ ∑ p ∈ T, ENNReal.ofReal p.2 ^ d < c := by
  classical
  lift δ to ℝ≥0 using hδ.le
  obtain ⟨ι, _, t, r, -, hAt, hr, hsum⟩ :=
    exists_isOpen_cover_radii_tsum_rpow_lt hAc (NNReal.coe_pos.1 hδ)
  -- Each `t i` lies in the open ball of radius `r i` about any of its points `y i`.
  choose y hy using fun i => (hr i).1
  have hAB : A ⊆ ⋃ i, ball (y i) (r i) := hAt.trans <| iUnion_mono fun i z hz => by
    rw [mem_ball, ← edist_lt_ofReal, ENNReal.ofReal_coe_nnreal]
    exact (edist_le_ediam_of_mem hz (hy i)).trans_lt (hr i).2.1
  obtain ⟨T, hT⟩ := hA.elim_finite_subcover _ (fun _ => isOpen_ball) hAB
  refine ⟨T.image fun i => (y i, (r i : ℝ)), ?_, by simpa using hT, ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩
    exact ⟨NNReal.coe_pos.2 (ENNReal.coe_pos.1 (pos_of_gt (hr i).2.1)),
      NNReal.coe_le_coe.2 (hr i).2.2⟩
  calc ∑ p ∈ T.image (fun i => (y i, (r i : ℝ))), ENNReal.ofReal p.2 ^ d
      ≤ ∑ i ∈ T, ENNReal.ofReal (r i) ^ d := Finset.sum_image_le_of_nonneg fun _ _ => zero_le
    _ = ∑ i ∈ T, (r i : ℝ≥0∞) ^ d := by simp only [ENNReal.ofReal_coe_nnreal]
    _ ≤ ∑' i, (r i : ℝ≥0∞) ^ d := sum_le_tsum _
    _ < c := hsum

end TauCeti
