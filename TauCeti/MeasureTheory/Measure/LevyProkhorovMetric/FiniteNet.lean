/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.MeasurableSpace.Metric

/-!
# Discretization of measures on finite nets

A finite `ε`-net of an extended pseudometric space gives measurable approximations of measures
on that space. If the open sets are measurable, one measurable map into the net displaces each point
by at most `ε` and works for all measures. A probability measure also has such an approximation on
the subtype of net points without any measurability assumption on open sets.

The first construction uses a nearest-point map, obtained from
`TauCeti.exists_measurable_edist_eq_infEDist`, which is built on Mathlib's
`MeasureTheory.SimpleFunc.nearestPt`. The probability construction uses measurable hulls of the
net's distance bounds.

## Main results

* `TauCeti.exists_measurable_edist_le_and_levyProkhorovEDist_map_le`: a finite-net projection
  with displacement and Lévy–Prokhorov edistance at most `ε`.
* `MeasureTheory.Measure.exists_probabilityMeasure_levyProkhorovEDist_map_le`: a probability
  measure on the net whose pushforward has Lévy–Prokhorov edistance at most `ε` from the original
  measure, with no measurability assumption on open sets.

## References

* R. Abraham, J.-F. Delmas, P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14,
  arXiv:1202.5464v1, proof of Lemma 4.3, p. 8: finite nets `S_k` with
  `d_H(X, S_k) ≤ 1/k` and measures `μ_k` on them with `d_P(μ_k, μ) ≤ 1/k`.
* random-trees-lean v1.0.1, `BGW/MetricMeasure/GHPFiniteApproximation.lean`
  (`exists_measurable_net_projection`, `ghpDistance_finite_projection_le`), where a measurable net
  projection and the Lévy–Prokhorov and Hausdorff bounds of a finite net are proved for compact
  metric spaces, with real-valued distances.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

namespace TauCeti

variable [OpensMeasurableSpace X]

/-- For a finite `ε`-net, there is one measurable map into the net that moves each point by at
most `ε` and pushes every measure forward to within Lévy–Prokhorov edistance `ε` of that measure.
The net need not be assumed nonempty. -/
theorem exists_measurable_edist_le_and_levyProkhorovEDist_map_le {s : Finset X} {ε : ℝ≥0∞}
    (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) :
    ∃ T : X → X, Measurable T ∧ (∀ x, T x ∈ s) ∧ (∀ x, edist x (T x) ≤ ε) ∧
      ∀ μ : Measure X, levyProkhorovEDist (μ.map T) μ ≤ ε := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨id, measurable_id, isEmptyElim, isEmptyElim, fun μ ↦ by simp⟩
  obtain ⟨y, hy, -⟩ := hε x₀
  obtain ⟨T, hTm, hTs, hT⟩ := exists_measurable_edist_eq_infEDist ⟨y, hy⟩
  have hTle (x : X) : edist x (T x) ≤ ε := by
    rw [hT x]
    obtain ⟨y, hy, hxy⟩ := hε x
    exact (Metric.infEDist_le_edist_of_mem hy).trans hxy
  refine ⟨T, hTm, hTs, hTle, fun μ ↦ ?_⟩
  have hcomm (x : X) : edist (T x) (id x) ≤ ε := by
    simpa only [id_eq, edist_comm] using hTle x
  simpa only [Measure.map_id] using
    Measure.levyProkhorovEDist_map_le_of_edist_le μ hTm.aemeasurable
      measurable_id.aemeasurable (.of_forall hcomm)

end TauCeti

namespace MeasureTheory.Measure

/-- Forward inequality for an almost-everywhere measurable map which picks an enumerated net
point through a measurable hull of its distance bound. -/
private theorem map_apply_le_thickening_of_net (μ : Measure X) {s : Finset X} {ε : ℝ≥0∞}
    {T : X → X} (hT : AEMeasurable T μ) {g : ℕ → s} {k : X → ℕ}
    (hTg : ∀ x, T x = (g (k x) : X)) (B : ℕ → Set X)
    (hB : ∀ n x, x ∈ B n ↔ edist x (g n : X) ≤ ε)
    (hk : ∀ x, x ∈ toMeasurable μ (B (k x))) {A : Set X} {r : ℝ≥0∞}
    (hεr : ε < r) (hr : r < ∞) (hA : MeasurableSet A) :
    (μ.map T) A ≤ μ (Metric.thickening r.toReal A) := by
  have hpre : T ⁻¹' A ⊆ ⋃ n ∈ {n : ℕ | (g n : X) ∈ A}, toMeasurable μ (B n) := by
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨k x, ?_, hk x⟩
    have hxA : (g (k x) : X) ∈ A := by
      rw [← hTg x]
      exact hx
    exact hxA
  have hcount : {n : ℕ | (g n : X) ∈ A}.Countable := Set.to_countable _
  rw [Measure.map_apply_of_aemeasurable hT hA]
  calc
    μ (T ⁻¹' A) ≤ μ (⋃ n ∈ {n : ℕ | (g n : X) ∈ A}, toMeasurable μ (B n)) :=
      measure_mono hpre
    _ = μ (⋃ n ∈ {n : ℕ | (g n : X) ∈ A}, B n) := measure_biUnion_toMeasurable hcount B
    _ ≤ μ (Metric.thickening r.toReal A) := measure_mono fun x hx ↦ by
      obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.1 hx
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      refine ⟨g n, hn, ((hB n x).1 hx).trans_lt ?_⟩
      rwa [ENNReal.ofReal_toReal hr.ne]

/-- Reverse inequality for the same hull selector, up to a null set. -/
private theorem le_map_thickening_of_net (μ : Measure X) [IsFiniteMeasure μ] {s : Finset X}
    {ε : ℝ≥0∞} {T : X → X} (hT : AEMeasurable T μ) {g : ℕ → s} {k : X → ℕ}
    (hTg : ∀ x, T x = (g (k x) : X)) (B : ℕ → Set X)
    (hB : ∀ n x, x ∈ B n ↔ edist x (g n : X) ≤ ε)
    (hk : ∀ x, x ∈ toMeasurable μ (B (k x))) {A : Set X} {r : ℝ≥0∞}
    (hεr : ε < r) (hr : r < ∞) (hA : MeasurableSet A) :
    μ A ≤ (μ.map T) (Metric.thickening r.toReal A) := by
  have hnull (n : ℕ) (hn : (g n : X) ∉ Metric.thickening r.toReal A) :
      μ (toMeasurable μ (B n) ∩ A) = 0 := by
    rw [Measure.measure_toMeasurable_inter hA (measure_ne_top _ _)]
    have hBA : B n ∩ A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      apply hn
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      have hxlt : edist (g n : X) x < ENNReal.ofReal r.toReal := by
        rw [edist_comm]
        exact ((hB n x).1 hx.1).trans_lt (hεr.trans_le (by rw [ENNReal.ofReal_toReal hr.ne]))
      exact ⟨x, hx.2, hxlt⟩
    rw [hBA, measure_empty]
  have hcount : {n : ℕ | (g n : X) ∉ Metric.thickening r.toReal A}.Countable := Set.to_countable _
  have hnulls : μ (⋃ n ∈ {n : ℕ | (g n : X) ∉ Metric.thickening r.toReal A},
      toMeasurable μ (B n) ∩ A) = 0 :=
    measure_biUnion_null_iff hcount |>.2 fun n hn ↦ hnull n hn
  have hbad : μ (A \ (T ⁻¹' Metric.thickening r.toReal A)) = 0 := by
    refine measure_mono_null ?_ hnulls
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨k x, ?_, hk x, hx.1⟩
    intro hn
    have hxT : T x ∈ Metric.thickening r.toReal A := by rwa [hTg x]
    exact hx.2 hxT
  calc
    μ A ≤ μ (T ⁻¹' Metric.thickening r.toReal A) := measure_mono_ae (ae_subset.mpr hbad)
    _ ≤ (μ.map T) (Metric.thickening r.toReal A) := Measure.le_map_apply hT _

/-- Every probability measure has a probability measure on a finite `ε`-net whose pushforward to
the carrier is within Lévy–Prokhorov edistance `ε` of the original measure. The measure constructed
here is the image under a measurable map into the net. The net need not be assumed nonempty, and
some of its points may receive mass `0`. -/
theorem exists_probabilityMeasure_levyProkhorovEDist_map_le
    (μ : Measure X) [IsProbabilityMeasure μ] {s : Finset X} {ε : ℝ≥0∞}
    (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) :
    ∃ ν : ProbabilityMeasure s, levyProkhorovEDist ((ν : Measure s).map ((↑) : s → X)) μ ≤ ε := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨y₀, hy₀, -⟩ := hε x₀
  have : Nonempty s := ⟨⟨y₀, hy₀⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat s
  let B : ℕ → Set X := fun n ↦ {x | edist x (g n : X) ≤ ε}
  -- This local membership equation passes the distance condition to both helper lemmas.
  have hB (n : ℕ) (x : X) : x ∈ B n ↔ edist x (g n : X) ≤ ε := Iff.rfl
  have hcover (x : X) : ∃ n, x ∈ toMeasurable μ (B n) := by
    obtain ⟨y, hy, hxy⟩ := hε x
    obtain ⟨n, hn⟩ := hg ⟨y, hy⟩
    refine ⟨n, subset_toMeasurable μ (B n) ((hB n x).2 ?_)⟩
    rwa [congrArg Subtype.val hn]
  let k : X → ℕ := fun x ↦ Nat.find (hcover x)
  have hk : Measurable k :=
    measurable_find hcover fun n ↦ measurableSet_toMeasurable μ (B n)
  have hF : Measurable (g ∘ k) := measurable_from_nat.comp hk
  have hT : Measurable (((↑) : s → X) ∘ (g ∘ k)) := measurable_subtypeVal.comp hF
  -- The helper interface needs this definitional equation for the selected net point.
  have hTF (x : X) : (((↑) : s → X) ∘ (g ∘ k)) x = (g (k x) : X) := rfl
  refine ⟨(μ.map (g ∘ k)).toProbabilityMeasure, ?_⟩
  rw [Measure.coe_toProbabilityMeasure, Measure.map_map measurable_subtypeVal hF]
  apply MeasureTheory.levyProkhorovEDist_le_of_forall (μ.map (((↑) : s → X) ∘ (g ∘ k))) μ ε
  intro r A hεr hr hA
  have hfirst (x : X) : x ∈ toMeasurable μ (B (k x)) := Nat.find_spec (hcover x)
  exact ⟨le_add_right (map_apply_le_thickening_of_net μ hT.aemeasurable hTF B hB hfirst hεr hr hA),
    le_add_right (le_map_thickening_of_net μ hT.aemeasurable hTF B hB hfirst hεr hr hA)⟩

end MeasureTheory.Measure
