/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Doubling.Covering
public import TauCeti.MeasureTheory.Group.LIntegral

/-!
# A maximal inequality for a measure preserving group action

Apply the covering bound in the acting group to each orbit. Integration
over the base point transfers the estimate to the original measure.
The resulting bound is uniform over all positive indices in a doubling family.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory.DoublingFamily

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [MulAction H X] [MeasurableSMul₂ H X] {m : Measure H} {A : Set X}
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  [SigmaCompactSpace H] [m.IsMulRightInvariant]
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
    have hA : MeasurableSet ((· • x) ⁻¹' A : Set H) :=
      ha.preimage (measurable_id.smul_const x)
    apply h.covering_bound (hc.measurableSet.inter hA) (N := N)
    intro u hu
    obtain ⟨n, hn, hle, hme⟩ := hf (u • x) hu.2
    refine ⟨n, hn, hle, hme.trans ?_⟩
    rw [← measure_preimage_mul_right m u⁻¹ (F n ∩ (· • u • x) ⁻¹' A), ← image_mul_right]
    apply measure_mono
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, mul_mem_mul (h.mono hn hN hle hv) hu.1, by
      simpa only [Set.mem_preimage, mul_smul] using hv'⟩
  have hi := lintegral_mono (μ := μ) hp
  rw [lintegral_const_mul _ (hb.measurableSet.measurable_visits hs),
    lintegral_const_mul _ (hc.measurableSet.measurable_visits ha),
    hb.measurableSet.lintegral_visits hs, hc.measurableSet.lintegral_visits ha] at hi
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
  rw [ofPred_exists, measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  refine iSup_le fun N ↦ h.finite_bound ha r (Nat.succ_pos N) ?_ ?_
  · rw [Set.accumulate_def]
    apply MeasurableSet.biUnion (Set.to_countable _)
    intro n _
    by_cases hn : 0 < n
    · simp only [hn, true_and]
      exact measurableSet_lt measurable_const
        ((h.compact n hn).measurableSet.measurable_visits ha)
    · simp [hn]
  · intro x hx
    obtain ⟨n, hle, hn, hh⟩ := Set.mem_accumulate.mp hx
    exact ⟨n, hn, hle.trans (Nat.le_succ N), hh.le⟩

end MeasureTheory.DoublingFamily
