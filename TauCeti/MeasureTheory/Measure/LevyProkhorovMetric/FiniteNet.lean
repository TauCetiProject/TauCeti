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

A finite `ε`-net of an extended pseudometric space gives a measurable approximation of every
measure on that space. One measurable map into the net, displacing each point by at most `ε`, works
for all measures; for a probability measure it produces a probability measure on the subtype of net
points. The construction uses a nearest-point map, obtained from
`TauCeti.exists_measurable_edist_eq_infEDist`, which is built on Mathlib's
`MeasureTheory.SimpleFunc.nearestPt`.

## Main results

* `TauCeti.exists_measurable_edist_le_and_levyProkhorovEDist_map_le`: a finite-net projection
  with displacement and Lévy–Prokhorov edistance at most `ε`.
* `MeasureTheory.Measure.exists_probabilityMeasure_levyProkhorovEDist_map_le_and_hausdorffEDist_le`:
  the probability-measure form, together with the Hausdorff bound between the net and the carrier.

## References

* R. Abraham, J.-F. Delmas, P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14,
  arXiv:1202.5464v1, proof of Lemma 4.3, p. 8: finite nets `S_k` with
  `d_H(X, S_k) ≤ 1/k` and measures `μ_k` on them with `d_P(μ_k, μ) ≤ 1/k`.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

namespace TauCeti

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

/-- Every probability measure `μ` has a probability measure `ν` on a finite `ε`-net whose
pushforward to the carrier has Lévy–Prokhorov edistance at most `ε` from `μ`. The net also has
Hausdorff edistance at most `ε` from the whole carrier. The net need not be assumed nonempty, and
some of its points may receive mass `0`. -/
theorem exists_probabilityMeasure_levyProkhorovEDist_map_le_and_hausdorffEDist_le
    (μ : Measure X) [IsProbabilityMeasure μ] {s : Finset X} {ε : ℝ≥0∞}
    (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) :
    ∃ ν : ProbabilityMeasure s, levyProkhorovEDist ((ν : Measure s).map ((↑) : s → X)) μ ≤ ε ∧
      Metric.hausdorffEDist (s : Set X) Set.univ ≤ ε := by
  obtain ⟨T, hTm, hTs, -, hLP⟩ :=
    TauCeti.exists_measurable_edist_le_and_levyProkhorovEDist_map_le hε
  let Ts : X → s := Set.codRestrict T s hTs
  have hTsm : Measurable Ts := Measurable.codRestrict hTm hTs
  have hcomp : ((↑) : s → X) ∘ Ts = T := by
    funext x
    exact Set.val_codRestrict_apply T s hTs x
  refine ⟨⟨μ.map Ts, inferInstance⟩, ?_, ?_⟩
  · rw [ProbabilityMeasure.coe_mk, Measure.map_map measurable_subtypeVal hTsm, hcomp]
    exact hLP μ
  · apply Metric.hausdorffEDist_le_of_mem_edist
    · intro x _
      exact ⟨x, Set.mem_univ x, by simp⟩
    · intro x _
      exact hε x

end MeasureTheory.Measure
