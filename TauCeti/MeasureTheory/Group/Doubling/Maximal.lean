/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Doubling.Covering
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Action.Fiber

/-!
# A maximal inequality for a measure preserving group action

We prove a weak-type maximal inequality for averages over a `DoublingFamily` under
a measure-preserving action. The bound is uniform in the positive index.
`UniformVisits.lean` applies it to obtain uniform visit estimates.
The proof uses the Calderón transference principle.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7,
  Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology symmDiff

namespace MeasureTheory.DoublingFamily

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [MulAction H X] [MeasurableSMul₂ H X] {m : Measure H} {A : Set X}
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]

private theorem lintegral_orbit [SFinite m] {f : X → ℝ≥0∞} (hf : Measurable f) (B : Set H) :
    (∫⁻ x, ∫⁻ u in B, f (u • x) ∂m ∂μ) = m B * ∫⁻ x, f x ∂μ := by
  have hm : Measurable (fun p : X × H ↦ f (p.2 • p.1)) :=
    hf.comp (measurable_snd.smul measurable_fst)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [fun u : H ↦ (measurePreserving_smul u μ).lintegral_comp hf]
  rw [setLIntegral_const, mul_comm]

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  [SigmaCompactSpace H] [m.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts m]
  {F : ℕ → Set H} {D : ℝ≥0∞} (h : DoublingFamily m F D)

include h

private theorem finite_bound {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞)
    {N : ℕ} (hN : 0 < N) {S : Set X} (hs : MeasurableSet S)
    (hS : ∀ x ∈ S, ∃ n, 0 < n ∧ n ≤ N ∧ r * m (F n) ≤ ∫⁻ u in F n, f (u • x) ∂m)
    {K : Set H} (hk : IsCompact K) (hk0 : 0 < m K) {c : ℝ≥0∞}
    (hc : m (F N * K) ≤ c * m K) :
    r * μ S ≤ D * c * ∫⁻ x, f x ∂μ := by
  have := h.locallyCompactSpace
  have hp (x : X) : r * m (K ∩ (· • x) ⁻¹' S) ≤
      D * ∫⁻ u in F N * K, f (u • x) ∂m := by
    apply h.maximal_ineq_translate_of_le (N := N)
    intro u hu
    obtain ⟨n, hn, hle, hme⟩ := hS (u • x) hu.2
    refine ⟨n, hn, hle, ?_, hme.trans_eq ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact mul_mem_mul (h.mono hn hN hle hv) hu.1
    · simpa only [mul_smul] using (measurePreserving_mul_right m u).setLIntegral_comp_emb
        (measurableEmbedding_mulRight u) (fun g ↦ f (g • x)) (F n)
  have hm : Measurable fun x : X ↦ ∫⁻ u in F N * K, f (u • x) ∂m :=
    (hf.comp measurable_smul).lintegral_prod_left'
  have hi := lintegral_mono (μ := μ) hp
  rw [lintegral_const_mul _ (measurable_measure_inter_preimage_smul m hs hk.measurableSet),
    lintegral_const_mul _ hm, lintegral_measure_inter_preimage_smul m μ hs hk.measurableSet,
    lintegral_orbit hf] at hi
  apply (ENNReal.mul_le_mul_iff_right hk0.ne' hk.measure_lt_top.ne).mp
  calc
    m K * (r * μ S) = r * (m K * μ S) := mul_left_comm _ _ _
    _ ≤ D * (m (F N * K) * ∫⁻ x, f x ∂μ) := hi
    _ ≤ D * (c * m K * ∫⁻ x, f x ∂μ) := by gcongr
    _ = m K * (D * c * ∫⁻ x, f x ∂μ) := by ac_rfl

/-- The weak maximal bound for nonnegative functions. The transfer cost c bounds the
volume ratio for a compact test set K that can depend on the last index N. -/
theorem maximal_ineq_lintegral (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : ∀ N, 0 < N → ∃ K : Set H, IsCompact K ∧ 0 < m K ∧ m (F N * K) ≤ c * m K) :
    r * μ {x | ∃ n, 0 < n ∧ r * m (F n) < ∫⁻ u in F n, f (u • x) ∂m} ≤
      D * c * ∫⁻ x, f x ∂μ := by
  have := h.locallyCompactSpace
  rw [ofPred_exists, measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  refine iSup_le fun N ↦ ?_
  obtain ⟨K, hk, hk0, hb⟩ := hc (N + 1) (Nat.succ_pos N)
  refine h.finite_bound hf r (Nat.succ_pos N) ?_ ?_ hk hk0 hb
  · rw [Set.accumulate_def]
    apply MeasurableSet.biUnion (Set.to_countable _)
    intro n _
    by_cases hn : 0 < n
    · simp only [hn, true_and]
      exact measurableSet_lt measurable_const (hf.comp measurable_smul).lintegral_prod_left'
    · simp [hn]
  · intro x hx
    obtain ⟨n, hle, hn, hh⟩ := Set.mem_accumulate.mp hx
    exact ⟨n, hn, hle.trans (Nat.le_succ N), hh.le⟩

variable [m.IsOpenPosMeasure]

/-- The maximal bound for visits to a measurable set. Doubling bounds the transfer
cost when we use the last window itself as the test set. -/
theorem maximal_ineq (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    (ha : MeasurableSet A) (r : ℝ≥0∞) :
    r * μ {x | ∃ n, 0 < n ∧ r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)} ≤ D * D * μ A := by
  have hb := h.maximal_ineq_lintegral μ (measurable_const.indicator ha :
    Measurable (A.indicator (fun _ ↦ (1 : ℝ≥0∞)))) r (c := D) fun N hN ↦
      ⟨F N, h.compact N hN, m.measure_pos_of_mem_nhds (h.nhds N hN), h.bound N hN⟩
  have hi (n : ℕ) (x : X) :
      (∫⁻ u in F n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u • x) ∂m) =
        m (F n ∩ (· • x) ⁻¹' A) := by
    have hx : MeasurableSet ((fun u : H ↦ u • x) ⁻¹' A) :=
      ha.preimage (measurable_id.smul_const x)
    simp_rw [← Set.indicator_comp_right (fun u : H ↦ u • x)]
    simp only [Function.comp_def]
    rw [lintegral_indicator_const hx, one_mul,
      Measure.restrict_apply hx, inter_comm]
  simpa only [hi, lintegral_indicator_const ha, one_mul] using hb

end MeasureTheory.DoublingFamily
