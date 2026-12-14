/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Doubling.Covering
public import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Group.Prod

/-!
# A maximal inequality for a measure preserving group action

Apply the covering bound in the acting group to each orbit. Integration
over the base point transfers the estimate to the original measure.
The resulting bound is uniform over all indices in a doubling family.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory.DoublingFamily

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [MulAction H X] [MeasurableSMul₂ H X] {m : Measure H} {A : Set X}
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]

private theorem measurable_visits [SFinite m] {B : Set H}
    (hb : MeasurableSet B) (ha : MeasurableSet A) :
    Measurable (fun x : X ↦ m (B ∩ (· • x) ⁻¹' A)) :=
  measurable_measure_prodMk_right ((hb.preimage measurable_fst).inter
    (ha.preimage (measurable_fst.smul measurable_snd)))

/-- The expected volume of visits to a measurable set. -/
theorem lintegral_visits [SFinite m] {B : Set H} (hb : MeasurableSet B) (ha : MeasurableSet A) :
    ∫⁻ x, m (B ∩ (· • x) ⁻¹' A) ∂μ = m B * μ A := by
  let S : Set (H × X) := {p | p.1 ∈ B ∧ p.1 • p.2 ∈ A}
  have hs : MeasurableSet S := (hb.preimage measurable_fst).inter
    (ha.preimage (measurable_fst.smul measurable_snd))
  change ∫⁻ x, m ((fun u ↦ (u, x)) ⁻¹' S) ∂μ = _
  rw [← Measure.prod_apply_symm hs, Measure.prod_apply hs, mul_comm,
    ← lintegral_indicator_const hb (μ A)]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ B
  · rw [indicator_of_mem hu]
    simp only [S, preimage_ofPred_eq, hu, true_and]
    exact measure_preimage_smul μ u A
  · simp [S, hu]

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  [TopologicalSpace.SeparableSpace H] [m.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
  {F : ℕ → Set H} {D : ℝ≥0∞} (h : DoublingFamily m F D)

include h

private theorem finite_bound (ha : MeasurableSet A) (r : ℝ≥0∞)
    {N : ℕ} (hN : 0 < N) {S : Set X} (hs : MeasurableSet S)
    (hf : ∀ x ∈ S, ∃ n, 0 < n ∧ n ≤ N ∧ r * m (F n) ≤ m (F n ∩ (· • x) ⁻¹' A)) :
    r * μ S ≤ D * D * μ A := by
  have hb := h.compact N hN
  have := hb.locallyCompactSpace_of_mem_nhds_of_group (h.nhds N hN)
  have hc := hb.mul hb
  have hp (x : X) : r * m (F N ∩ (· • x) ⁻¹' S) ≤
      D * m ((F N * F N) ∩ (· • x) ⁻¹' A) := by
    apply h.covering_bound (hc.measurableSet.inter
      (ha.preimage (measurable_id.smul measurable_const))) (N := N)
    intro u hu
    obtain ⟨n, hn, hle, hme⟩ := hf (u • x) hu.2
    refine ⟨n, hn, hle, hme.trans ?_⟩
    rw [← measure_preimage_mul_right m u⁻¹ (F n ∩ (· • u • x) ⁻¹' A), ← image_mul_right]
    apply measure_mono
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, mul_mem_mul (h.mono hle hv) hu.1, by
      change (v * u) • x ∈ A
      rw [mul_smul]
      exact hv'⟩
  have hi := lintegral_mono (μ := μ) hp
  rw [lintegral_const_mul _ (measurable_visits hb.measurableSet hs),
    lintegral_const_mul _ (measurable_visits hc.measurableSet ha),
    lintegral_visits hb.measurableSet hs, lintegral_visits hc.measurableSet ha] at hi
  apply (ENNReal.mul_le_mul_iff_right (m.measure_pos_of_mem_nhds (h.nhds N hN)).ne'
    hb.measure_lt_top.ne).mp
  calc
    m (F N) * (r * μ S) = r * (m (F N) * μ S) := mul_left_comm _ _ _
    _ ≤ D * (m (F N * F N) * μ A) := hi
    _ ≤ D * (D * m (F N) * μ A) := by gcongr; exact h.bound N hN
    _ = m (F N) * (D * D * μ A) := by ac_rfl

/-- The weak maximal inequality. The factor `D * D` accounts for the
covering step and the passage from an orbit to the invariant measure. -/
theorem maximal_bound (ha : MeasurableSet A) (r : ℝ≥0∞) :
    r * μ {x | ∃ n, 0 < n ∧ r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)} ≤ D * D * μ A := by
  have := (h.compact 1 (by decide)).locallyCompactSpace_of_mem_nhds_of_group (h.nhds 1 (by decide))
  let S : ℕ → Set X := fun N ↦ {x | ∃ n, 0 < n ∧ n ≤ N + 1 ∧
    r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)}
  have hmono : Monotone S := by
    rintro N M h _ ⟨n, hn, hle, hm⟩
    exact ⟨n, hn, hle.trans (Nat.add_le_add_right h _), hm⟩
  have hmeas (N) : MeasurableSet (S N) := by
    unfold S
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : 0 < n ∧ n ≤ N + 1
    · simp only [hn.1, hn.2, true_and]
      exact measurableSet_lt measurable_const
        (measurable_visits (h.compact n hn.1).measurableSet ha)
    · simp only [← and_assoc, hn, false_and, ofPred_false]
      exact MeasurableSet.empty
  apply le_trans (b := r * μ (⋃ N, S N))
  · apply mul_le_mul_right
    apply measure_mono
    rintro x ⟨n, hn, hh⟩
    exact mem_iUnion.mpr ⟨n, n, hn, n.le_succ, hh⟩
  rw [hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun N ↦ h.finite_bound ha r (Nat.succ_pos N) (hmeas N) ?_
  rintro x ⟨n, hn, hl, hh⟩
  exact ⟨n, hn, hl, hh.le⟩

end MeasureTheory.DoublingFamily
