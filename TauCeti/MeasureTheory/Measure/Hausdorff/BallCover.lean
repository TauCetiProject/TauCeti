/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Covers by small sets and balls with `d`-dimensional sum below a bound

In an extended metric space, a set `A` with `μH[d] A < c` has, for every `δ > 0`, a countable cover
by nonempty sets of diameters less than radii `r i ≤ δ` with `∑ (r i) ^ d < c`
(`TauCeti.exists_cover_radii_tsum_rpow_lt`). The radii are positive, unlike the diameters in the
definition of `μH[d]`, which vanish for singletons.

In a metric space, a compact set `A` with `μH[d] A < c` is covered, for every `δ > 0`, by finitely
many open balls of radii in `(0, δ]` whose radii have `d`-th powers summing to less than `c`
(`TauCeti.exists_finset_ball_cover_sum_rpow_lt_of_isCompact`). No covering constant is lost
in passing from the sets of small diameter in the definition of `μH[d]` to balls: a nonempty set
of diameter below `δ` lies in a ball about any of its points whose radius `ρ ≤ δ` has `ρ ^ d`
arbitrarily close to the `d`-th power of the diameter
(`TauCeti.exists_ball_superset_rpow_le_ediam_rpow_add`).

## References

* H. Federer, *Geometric Measure Theory*, 2.10.2.
-/

public section

namespace TauCeti

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

/-- A nonempty set `s` of extended diameter below `ofReal δ` lies in an open ball about any of its
points, with radius `ρ ∈ (0, δ]` satisfying `ofReal ρ ^ d ≤ ediam s ^ d + ε`. -/
theorem exists_ball_superset_rpow_le_ediam_rpow_add {Y : Type*} [PseudoMetricSpace Y]
    {s : Set Y} {y : Y} (hy : y ∈ s) {δ : ℝ} (hsδ : ediam s < ENNReal.ofReal δ) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) (d : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ s ⊆ ball y ρ ∧ ENNReal.ofReal ρ ^ d ≤ ediam s ^ d + ε := by
  have hδ : 0 < δ := ENNReal.ofReal_pos.1 (zero_le.trans_lt hsδ)
  -- a radius just above the diameter, with `d`-th power close to that of the diameter
  obtain ⟨η, hη0, hηδ, hηd⟩ := ENNReal.exists_pos_forall_mem_Icc_rpow_le_add hsδ hε d
  have hρ : ENNReal.ofReal (ediam s + η).toReal = ediam s + η :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hηδ)
  have hlt : ediam s < ENNReal.ofReal (ediam s + η).toReal := by
    rw [hρ]
    exact ENNReal.lt_add_right hsδ.ne_top (by exact_mod_cast hη0.ne')
  refine ⟨(ediam s + η).toReal, ENNReal.ofReal_pos.1 (zero_le.trans_lt hlt),
    ENNReal.toReal_le_of_le_ofReal hδ.le hηδ, fun z hz => ?_, ?_⟩
  · rw [mem_ball, ← edist_lt_ofReal]
    exact (edist_le_ediam_of_mem hz hy).trans_lt hlt
  · rw [hρ]
    exact hηd _ ⟨le_self_add, le_rfl⟩

/-- A set `A` with `μH[d] A < c` has, for every `δ > 0`, a countable cover by nonempty sets `t i`
of diameter less than `r i`, for some radii `r i ≤ δ` with `∑ (r i) ^ d < c`. -/
theorem exists_cover_radii_tsum_rpow_lt {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {A : Set X} {d : ℝ} {c : ℝ≥0∞} (hA : μH[d] A < c) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Countable ι) (t : ι → Set X) (r : ι → ℝ≥0), A ⊆ ⋃ i, t i ∧
      (∀ i, (t i).Nonempty ∧ ediam (t i) < r i ∧ r i ≤ δ) ∧ ∑' i, (r i : ℝ≥0∞) ^ d < c := by
  have hδ2 : (0 : ℝ≥0∞) < (δ / 2 : ℝ≥0) := ENNReal.coe_pos.2 (half_pos hδ)
  rw [hausdorffMeasure_apply] at hA
  have h := (le_iSup₂ _ hδ2).trans_lt hA
  simp only [iInf_lt_iff] at h
  obtain ⟨t, hAt, htδ, hsum⟩ := h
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
    fun n => (ediam (t n) + η n).toNNReal, fun x hx => ?_, fun n => ⟨n.property, ?_, ?_⟩, ?_⟩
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
  obtain ⟨ι, _, t, r, hAt, hr, hsum⟩ := exists_cover_radii_tsum_rpow_lt hAc (NNReal.coe_pos.1 hδ)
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
