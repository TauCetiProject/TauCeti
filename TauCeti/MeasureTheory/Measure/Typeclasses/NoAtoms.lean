/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Trim

/-!
# Sierpiński's theorem for measures without atoms

A measure without atoms (`MeasureTheory.NoAtoms`) takes every value between `0` and `μ s` on
measurable subsets of a measurable set `s`. This is Sierpiński's theorem. No
topology or standard Borel structure on the underlying space is needed, so it applies to the
restriction of a measure to a sub-σ-algebra, through `MeasureTheory.Measure.trim`.

The proof is the classical one. Repeated halving gives measurable subsets of arbitrarily small
positive measure. A greedy exhaustion then adds, at each step, a disjoint piece of at least half
the largest admissible measure; if the union fell short of the target, a small subset of the
remainder would have been admissible at every step, and the pieces could not have summed to a
finite value.

## Main results

* `MeasureTheory.NoAtoms.exists_subset_measure_le`: a measurable set of positive measure has
  measurable subsets of arbitrarily small positive measure.
* `MeasureTheory.NoAtoms.exists_subset_measure_eq`: Sierpiński's theorem.
* `MeasureTheory.NoAtoms.exists_subset_measure_eq_trim`: Sierpiński's theorem inside a
  sub-σ-algebra on which the measure has no atoms.

## References

* W. Sierpiński, *Sur les fonctions d'ensemble additives et continues*, Fund. Math. 3 (1922),
  240–246.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.NoAtoms

variable {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α} [NoAtoms μ] {s : Set α}

/-- A measurable set of positive finite measure contains a measurable subset of positive measure
at most half of its own. -/
private theorem exists_subset_measure_le_half (hs : MeasurableSet s) (h0 : 0 < μ s)
    (htop : μ s ≠ ∞) : ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ μ s / 2 := by
  obtain ⟨t, hts, ht, ht0, hlt⟩ := exists_measurable_subset_lt hs h0
  by_cases hle : μ t ≤ μ s / 2
  · exact ⟨t, hts, ht, ht0, hle⟩
  have hdiff : μ (s \ t) = μ s - μ t :=
    measure_sdiff hts ht.nullMeasurableSet (ne_top_of_le_ne_top htop (measure_mono hts))
  refine ⟨s \ t, sdiff_subset, hs.diff ht, by rw [hdiff]; exact tsub_pos_of_lt hlt, ?_⟩
  rw [hdiff, tsub_le_iff_right]
  calc μ s = μ s / 2 + μ s / 2 := (ENNReal.add_halves _).symm
    _ ≤ μ s / 2 + μ t := add_le_add_right (not_le.1 hle).le _

/-- A measurable set of positive measure in a measure without atoms has measurable subsets of
arbitrarily small positive measure. -/
theorem exists_subset_measure_le (hs : MeasurableSet s) (h0 : 0 < μ s) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ ε := by
  -- Pass to a subset of finite positive measure.
  obtain ⟨s', hs's, hs', hs'0, hs'top⟩ : ∃ s' ⊆ s, MeasurableSet s' ∧ 0 < μ s' ∧ μ s' ≠ ∞ := by
    by_cases htop : μ s = ∞
    · obtain ⟨t, hts, ht, ht0, hlt⟩ := exists_measurable_subset_lt hs h0
      exact ⟨t, hts, ht, ht0, (htop ▸ hlt).ne⟩
    · exact ⟨s, subset_rfl, hs, h0, htop⟩
  -- Halve `k` times.
  have hhalf (k : ℕ) : ∃ t ⊆ s', MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ 2⁻¹ ^ k * μ s' := by
    induction k with
    | zero => exact ⟨s', subset_rfl, hs', hs'0, by simp⟩
    | succ k ih =>
      obtain ⟨t, hts, ht, ht0, htle⟩ := ih
      obtain ⟨u, hut, hu, hu0, hule⟩ :=
        exists_subset_measure_le_half ht ht0 (ne_top_of_le_ne_top hs'top (measure_mono hts))
      refine ⟨u, hut.trans hts, hu, hu0, hule.trans ?_⟩
      rw [ENNReal.div_eq_inv_mul, pow_succ', mul_assoc]
      gcongr
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.div_pos hε.ne' hs'top).ne'
  obtain ⟨t, hts, ht, ht0, htle⟩ := hhalf k
  exact ⟨t, hts.trans hs's, ht, ht0, htle.trans (ENNReal.mul_le_of_le_div hk.le)⟩

omit [NoAtoms μ] in
/-- One greedy step towards a subset of `s` of measure `c`. Given `t`, there is a measurable
piece `u ⊆ s \ t` which keeps the measure of `t ∪ u` at most `c` and has at least half the
measure of every such admissible piece. -/
private theorem exists_greedy_step {c : ℝ≥0∞} (hc : c ≠ ∞) (t : Set α) :
    ∃ u ⊆ s \ t, MeasurableSet u ∧ (μ t ≤ c → μ t + μ u ≤ c) ∧
      ∀ v ⊆ s \ t, MeasurableSet v → μ t + μ v ≤ c → μ v ≤ 2 * μ u := by
  set δ := ⨆ (v : Set α) (_ : v ⊆ s \ t ∧ MeasurableSet v ∧ μ t + μ v ≤ c), μ v
  have hle (v : Set α) (hv : v ⊆ s \ t ∧ MeasurableSet v ∧ μ t + μ v ≤ c) : μ v ≤ δ :=
    le_iSup₂_of_le v hv le_rfl
  rcases eq_or_ne δ 0 with hδ | hδ
  · exact ⟨∅, empty_subset _, .empty, by simp, fun v hvs hv hvc => by
      simpa [hδ] using hle v ⟨hvs, hv, hvc⟩⟩
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top hc <| iSup₂_le fun _ hv => le_add_self.trans hv.2.2
  obtain ⟨u, hu'⟩ := lt_iSup_iff.1 (ENNReal.half_lt_self hδ hδtop)
  obtain ⟨hu, hδu⟩ := lt_iSup_iff.1 hu'
  refine ⟨u, hu.1, hu.2.1, fun _ => hu.2.2, fun v hvs hv hvc => (hle v ⟨hvs, hv, hvc⟩).trans ?_⟩
  calc δ = 2 * (δ / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * μ u := by gcongr

/-- **Sierpiński's theorem.** A measure without atoms takes every value between `0` and `μ s` on
measurable subsets of a measurable set `s`. -/
theorem exists_subset_measure_eq (hs : MeasurableSet s) {c : ℝ≥0∞} (hc : c ≤ μ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ μ t = c := by
  rcases eq_or_ne c ∞ with rfl | hctop
  · exact ⟨s, subset_rfl, hs, top_le_iff.1 hc⟩
  choose u hus hu hadd hmax using fun t => exists_greedy_step (s := s) hctop t
  -- The greedy sequence: `T (k + 1) = T k ∪ u (T k)`.
  set T : ℕ → Set α := fun k => (fun t => t ∪ u t)^[k] ∅ with hT
  have hTsucc (k : ℕ) : T (k + 1) = T k ∪ u (T k) := Function.iterate_succ_apply' _ _ _
  have hdisj (k : ℕ) : Disjoint (T k) (u (T k)) :=
    disjoint_left.2 fun _ hx hu' => ((hus _) hu').2 hx
  have hinv (k : ℕ) : T k ⊆ s ∧ MeasurableSet (T k) ∧ μ (T k) ≤ c := by
    induction k with
    | zero => simp [hT]
    | succ k ih =>
      rw [hTsucc, measure_union (hdisj k) (hu _)]
      exact ⟨union_subset ih.1 ((hus _).trans sdiff_subset), ih.2.1.union (hu _), hadd _ ih.2.2⟩
  have hmono : Monotone T := monotone_nat_of_le_succ fun k => hTsucc k ▸ subset_union_left
  have hB : μ (⋃ k, T k) = ⨆ k, μ (T k) := hmono.measure_iUnion
  refine ⟨⋃ k, T k, iUnion_subset fun k => (hinv k).1, .iUnion fun k => (hinv k).2.1,
    le_antisymm (hB ▸ iSup_le fun k => (hinv k).2.2) (not_lt.1 fun hlt => ?_)⟩
  -- If the union falls short of `c`, a small piece of the remainder is admissible at each step.
  set B := ⋃ k, T k
  have hBs : B ⊆ s := iUnion_subset fun k => (hinv k).1
  have hBm : MeasurableSet B := .iUnion fun k => (hinv k).2.1
  have hrem : 0 < μ (s \ B) := by
    rw [measure_sdiff hBs hBm.nullMeasurableSet (ne_top_of_lt hlt)]
    exact tsub_pos_of_lt (hlt.trans_le hc)
  obtain ⟨v, hvs, hv, hv0, hvle⟩ := exists_subset_measure_le (hs.diff hBm) hrem (tsub_pos_of_lt hlt)
  have hstep (k : ℕ) : μ v ≤ 2 * μ (u (T k)) := by
    refine hmax _ v (hvs.trans (sdiff_subset_sdiff_right (subset_iUnion T k))) hv ?_
    calc μ (T k) + μ v ≤ μ B + (c - μ B) := add_le_add (measure_mono (subset_iUnion T k)) hvle
      _ = c := add_tsub_cancel_of_le hlt.le
  -- The pieces then grow linearly, contradicting `μ (T k) ≤ c < ∞`.
  have hgrow (k : ℕ) : k * μ v ≤ 2 * μ (T k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hTsucc, measure_union (hdisj k) (hu _), mul_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hstep k)
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hv0.ne'
    (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hctop)
  exact (hk.trans_le (hgrow k)).not_ge (by gcongr; exact (hinv k).2.2)

omit [NoAtoms μ] in
/-- **Sierpiński's theorem in a sub-σ-algebra.** If a measure has no atoms on a sub-σ-algebra `b`,
then every `b`-measurable set `s` contains `b`-measurable subsets of each measure between `0` and
`μ s`. -/
theorem exists_subset_measure_eq_trim {b : MeasurableSpace α} (hb : b ≤ m0)
    [NoAtoms (μ.trim hb)] (hs : MeasurableSet[b] s) {c : ℝ≥0∞} (hc : c ≤ μ s) :
    ∃ t ⊆ s, MeasurableSet[b] t ∧ μ t = c := by
  obtain ⟨t, hts, ht, hμt⟩ :=
    exists_subset_measure_eq (μ := μ.trim hb) hs (hc.trans_eq (trim_measurableSet_eq hb hs).symm)
  exact ⟨t, hts, ht, (trim_measurableSet_eq hb ht).symm.trans hμt⟩

end MeasureTheory.NoAtoms
