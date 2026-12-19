/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Countable closed-ball covers weighted by their radii

A ball of radius r has diameter at most twice r. Conversely a nonempty set of diameter d fits in
the closed ball of radius d about any of its points. These facts bound the ball-cover cost from
both sides by native diameter-gauge measures. When the gauge tends to zero from the right,
zero-radius balls can be enlarged at arbitrarily small summable cost.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
open Metric

namespace TauCeti

variable {X : Type*} [EMetricSpace X]

/-- The value of countable closed-ball covers at arbitrarily small scales, weighted by
their radii. Only indices in `I ⊆ ℕ` contribute balls or costs. Zero radii are permitted. -/
noncomputable def radiusCoverValue (m : ℝ≥0∞ → ℝ≥0∞) (s : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ),
    ⨅ (I : Set ℕ) (c : I → X) (r : I → ℝ≥0∞) (_ : s ⊆ ⋃ n, closedEBall (c n) (r n))
      (_ : ∀ n, r n ≤ δ), ∑' n, m (r n)

section

variable [MeasurableSpace X] [BorelSpace X]

/-- Recenter each nonempty covering set at one of its points. Its diameter is an
admissible ball radius. Empty covering sets contribute zero. -/
theorem radiusCoverValue_le_mkMetric {m : ℝ≥0∞ → ℝ≥0∞}
    (s : Set X) : radiusCoverValue m s ≤ Measure.mkMetric m s := by
  classical
  rw [radiusCoverValue, Measure.mkMetric_apply]
  refine iSup₂_le fun δ hδ ↦ le_iSup₂_of_le δ hδ ?_
  refine le_iInf fun t ↦ le_iInf fun hst ↦ le_iInf fun htd ↦ ?_
  let I := {n | (t n).Nonempty}
  let c (n : I) := (show (t n).Nonempty from n.property).some
  have hc : s ⊆ ⋃ n : I, closedEBall (c n) (ediam (t n)) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hst hx)
    have h : (t n).Nonempty := ⟨x, hn⟩
    exact mem_iUnion.mpr ⟨⟨n, h⟩, mem_closedEBall.mpr (edist_le_ediam_of_mem hn h.some_mem)⟩
  refine iInf_le_of_le I (iInf_le_of_le c (iInf_le_of_le (fun n ↦ ediam (t n))
    (iInf_le_of_le hc (iInf_le_of_le (fun n ↦ htd n) ?_))))
  exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ ↦ zero_le)
    (fun n ↦ le_iSup (fun _ : (t n).Nonempty ↦ m (ediam (t n))) n.property)
    CompleteLattice.summable CompleteLattice.summable

/-- A closed-ball cover at half the scale is a diameter cover at the original scale.
Its half-diameter gauge cost is at most the original radius gauge cost. -/
theorem mkMetric_half_le_radiusCoverValue {m : ℝ≥0∞ → ℝ≥0∞} (hm : Monotone m)
    (s : Set X) : Measure.mkMetric (fun d ↦ m (d / 2)) s ≤ radiusCoverValue m s := by
  rw [Measure.mkMetric_apply, radiusCoverValue]
  refine iSup₂_le fun δ hδ ↦ le_iSup₂_of_le (δ / 2) (by simp [hδ.ne']) ?_
  refine le_iInf fun I ↦ le_iInf fun c ↦ le_iInf fun r ↦ le_iInf fun hc ↦ le_iInf fun hr ↦ ?_
  classical
  let t (n : ℕ) := if h : n ∈ I then closedEBall (c ⟨n, h⟩) (r ⟨n, h⟩) else ∅
  have hcover : s ⊆ ⋃ n, t n := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion.mpr ⟨n.val, by simpa only [t, dite_eq_left n.property] using hn⟩
  refine iInf_le_of_le t (iInf_le_of_le hcover (iInf_le_of_le (fun n ↦ ?_) ?_))
  · by_cases h : n ∈ I
    · simp only [t, dite_eq_left h]
      exact ediam_closedEBall_le.trans (ENNReal.mul_le_of_le_div' (hr ⟨n, h⟩))
    · simp [t, h]
  · let cost := fun n ↦ ⨆ _ : (t n).Nonempty, m (ediam (t n) / 2)
    change ∑' n, cost n ≤ _
    have hs : Function.support cost ⊆ I := by
      intro n hn
      by_contra h
      exact hn (by simp [cost, t, h])
    rw [← tsum_subtype_eq_of_support_subset hs]
    unfold cost
    refine tsum_le_tsum fun n ↦ iSup_le fun _ ↦ hm ?_
    · simp only [t, dite_eq_left n.property]
      calc
        ediam (closedEBall (c n) (r n)) / 2 ≤ (2 * r n) / 2 := by
          gcongr
          exact ediam_closedEBall_le
        _ = r n := by rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

end

/-- The closed-ball cover convention using strictly positive radii
on the active indices `I ⊆ ℕ`. -/
noncomputable def positiveRadiusCoverValue (m : ℝ≥0∞ → ℝ≥0∞) (s : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ),
    ⨅ (I : Set ℕ) (c : I → X) (r : I → ℝ≥0∞) (_ : s ⊆ ⋃ n, closedEBall (c n) (r n))
      (_ : ∀ n, 0 < r n ∧ r n ≤ δ), ∑' n, m (r n)

/-- For gauges tending to zero at zero, requiring positive radii preserves the value.
Each zero-radius ball can be enlarged at arbitrarily small summable total cost. -/
theorem positiveRadiusCoverValue_eq {m : ℝ≥0∞ → ℝ≥0∞}
    (hm : Tendsto m (𝓝[>] 0) (𝓝 0)) (s : Set X) :
    positiveRadiusCoverValue m s = radiusCoverValue m s := by
  classical
  rw [positiveRadiusCoverValue, radiusCoverValue]
  apply le_antisymm
  · refine iSup₂_le fun δ hδ ↦ le_iSup₂_of_le δ hδ ?_
    refine le_iInf fun I ↦ le_iInf fun c ↦ le_iInf fun r ↦ le_iInf fun hc ↦ le_iInf fun hr ↦ ?_
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' I
    have small (n : I) : ∃ t : ℝ≥0∞, 0 < t ∧ t ≤ δ ∧ m t ≤ e n := by
      have h := hm.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr (he n)))
      have hδ' : ∀ᶠ t : ℝ≥0∞ in 𝓝[>] 0, t < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
      have hpos : ∀ᶠ t : ℝ≥0∞ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      exact ((hpos.and (hδ'.and h)).mono
        (fun _ ht ↦ ⟨ht.1, ht.2.1.le, ht.2.2.le⟩)).exists
    choose t ht htd htm using small
    let r' n := if r n = 0 then t n else r n
    have hle (n) : r n ≤ r' n := by by_cases h : r n = 0 <;> simp [r', h]
    have hcover := hc.trans (iUnion_mono fun n ↦ closedEBall_subset_closedEBall (hle n))
    have hb (n) : 0 < r' n ∧ r' n ≤ δ := by
      by_cases h : r n = 0
      · simpa only [r', ite_eq_left h] using And.intro (ht n) (htd n)
      · simpa only [r', ite_eq_right h] using And.intro (pos_iff_ne_zero.mpr h) (hr n)
    refine iInf_le_of_le I <|
      iInf_le_of_le c (iInf_le_of_le r' (iInf_le_of_le hcover (iInf_le_of_le hb ?_)))
    calc
      ∑' n, m (r' n) ≤ ∑' n, (m (r n) + e n) := by
        refine tsum_le_tsum fun n ↦ ?_
        by_cases h : r n = 0
        · exact (show m (r' n) ≤ e n by simpa [r', h] using htm n).trans (le_add_self)
        · simp [r', h]
      _ ≤ _ := by rw [tsum_add]; gcongr
  · refine iSup₂_le fun δ hδ ↦ le_iSup₂_of_le δ hδ ?_
    refine le_iInf fun I ↦ le_iInf fun c ↦ le_iInf fun r ↦ le_iInf fun hc ↦ le_iInf fun hr ↦ ?_
    exact iInf_le_of_le I <|
      iInf_le_of_le c (iInf_le_of_le r (iInf_le_of_le hc (iInf_le _ (fun n ↦ (hr n).2))))

end TauCeti
