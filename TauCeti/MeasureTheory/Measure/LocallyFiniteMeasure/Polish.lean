/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Compactness
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# The vague topology is Polish

Let `S` be a locally compact, second countable Hausdorff space with its Borel σ-algebra.
The space of locally finite measures on `S` with the vague topology is Polish.

We interleave the tests from
`TauCeti.exists_seq_compactlySupported_forall_integral_eq_imp_eq` with cut-offs for a
compact exhaustion. The former separate measures, while the latter bound the mass of
each compact set. The map given by the test integrals is proper: every sequence in
the preimage of a compact set has locally bounded masses and hence a vaguely
convergent subsequence whose limit is still in that preimage. This gives a closed
embedding into `ℕ → ℝ` and proves `TauCeti.LocallyFiniteMeasure.instPolishSpace`.
The induced embedding is recorded in
`TauCeti.LocallyFiniteMeasure.exists_seq_isEmbedding_integral`.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 4.5.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*,
  Vol. II, 2nd ed., Springer, 2008, Proposition 9.1.IV.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported

namespace TauCeti.LocallyFiniteMeasure

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- A cut-off together with its mass bound on the corresponding exhaustion set. -/
private def vagueCutoff (n : ℕ) :
    {f : C_c(S, ℝ) // ∀ μ : LocallyFiniteMeasure S,
      (μ : Measure S) ((default : CompactExhaustion S) n) ≤
        ENNReal.ofReal (∫ x, f x ∂(μ : Measure S))} :=
  let K : CompactExhaustion S := default
  let h := (K.isCompact n).exists_compactlySupported_measure_le_integral_le
    isOpen_univ (subset_univ _)
  ⟨h.choose, fun μ ↦ h.choose_spec.1 (μ : Measure S)⟩

/-- The measure-separating sequence interleaved with cut-offs for a compact exhaustion. -/
private def vagueTestSeq : ℕ → C_c(S, ℝ) :=
  Sum.elim (exists_seq_compactlySupported_forall_integral_eq_imp_eq S).choose
    (fun n ↦ (vagueCutoff n).val) ∘ Equiv.natSumNatEquivNat.symm

/-- The test integrals separate locally finite measures. -/
private theorem eq_of_forall_integral_vagueTestSeq_eq {μ ν : LocallyFiniteMeasure S}
    (h : ∀ n, ∫ x, vagueTestSeq n x ∂(μ : Measure S) =
      ∫ x, vagueTestSeq n x ∂(ν : Measure S)) : μ = ν := by
  apply ext
  apply (exists_seq_compactlySupported_forall_integral_eq_imp_eq S).choose_spec
  intro n
  simpa only [vagueTestSeq, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using
    h (Equiv.natSumNatEquivNat (Sum.inl n))

/-- The mass of a compact set is bounded by the integral of a single test for all measures. -/
private theorem exists_measure_le_ofReal_integral_vagueTestSeq {K : Set S} (hK : IsCompact K) :
    ∃ n, ∀ μ : LocallyFiniteMeasure S,
      (μ : Measure S) K ≤ ENNReal.ofReal (∫ x, vagueTestSeq n x ∂(μ : Measure S)) := by
  let L : CompactExhaustion S := default
  obtain ⟨m, hm⟩ := L.exists_superset_of_isCompact hK
  refine ⟨Equiv.natSumNatEquivNat (Sum.inr m), fun μ ↦ (measure_mono hm).trans ?_⟩
  simpa only [vagueTestSeq, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using
    (vagueCutoff m).property μ

/-- The coordinates of a locally finite measure are its integrals against the chosen tests. -/
private def vagueCoords (μ : LocallyFiniteMeasure S) (n : ℕ) : ℝ :=
  ∫ x, vagueTestSeq n x ∂(μ : Measure S)

private theorem vagueCoords_apply (μ : LocallyFiniteMeasure S) (n : ℕ) :
    vagueCoords μ n = ∫ x, vagueTestSeq n x ∂(μ : Measure S) := rfl

private theorem continuous_vagueCoords : Continuous (vagueCoords (S := S)) :=
  continuous_pi fun n ↦ by
    simpa only [vagueCoords_apply] using continuous_integral (vagueTestSeq n)

/-- Compact sets of coordinates have compact preimages in the vague topology. -/
private theorem isProperMap_vagueCoords : IsProperMap (vagueCoords (S := S)) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_vagueCoords, fun K hK ↦
    isCompact_of_isSeqCompact ?_⟩
  intro μs hμs
  let σ : ℕ → Measure S := fun k ↦ μs k
  have hmass (L : Set S) (hL : IsCompact L) : (⨆ ρ ∈ range σ, ρ L) ≠ ⊤ := by
    obtain ⟨n, hn⟩ := exists_measure_le_ofReal_integral_vagueTestSeq hL
    obtain ⟨M, hM⟩ := (hK.image (continuous_apply n)).bddAbove
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
    rw [iSup_range]
    exact iSup_le fun k ↦ (hn (μs k)).trans (ENNReal.ofReal_le_ofReal (hM ⟨_, hμs k, rfl⟩))
  obtain ⟨μ, φ, hμ, hφ, _, hlim⟩ :=
    exists_subseq_tendsto_integral_of_iSup_measure_ne_top σ hmass (.of_forall mem_range_self)
  let ν : LocallyFiniteMeasure S := mk μ
  have ht : Tendsto (μs ∘ φ) atTop (𝓝 ν) :=
    tendsto_iff_forall_integral_tendsto.2 fun f ↦ by
      simpa only [Function.comp_apply, σ, ν, toMeasure_mk] using hlim f
  refine ⟨ν, ?_, φ, hφ, ht⟩
  exact hK.isClosed.mem_of_tendsto ((continuous_vagueCoords.tendsto ν).comp ht)
    (.of_forall fun k ↦ hμs (φ k))

/-- The test coordinates give a closed embedding into the countable product of real lines. -/
private theorem isClosedEmbedding_vagueCoords : IsClosedEmbedding (vagueCoords (S := S)) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_vagueCoords
    (fun _ _ h ↦ eq_of_forall_integral_vagueTestSeq_eq fun n ↦ by
      simpa only [vagueCoords_apply] using congrFun h n)
    isProperMap_vagueCoords.isClosedMap

/-- There is a sequence of compactly supported continuous functions whose integrals
embed locally finite measures with the vague topology into `ℕ → ℝ`. -/
theorem exists_seq_isEmbedding_integral :
    ∃ g : ℕ → C_c(S, ℝ), IsEmbedding
      (fun μ : LocallyFiniteMeasure S ↦ fun n ↦ ∫ x, g n x ∂(μ : Measure S)) :=
  ⟨vagueTestSeq, isClosedEmbedding_vagueCoords.isEmbedding⟩

/-- **The space of locally finite measures is Polish** in the vague topology, on a locally compact
second countable Hausdorff space `S` with its Borel σ-algebra [Kallenberg, Lemma 4.5]. -/
instance instPolishSpace : PolishSpace (LocallyFiniteMeasure S) :=
  isClosedEmbedding_vagueCoords.polishSpace

end TauCeti.LocallyFiniteMeasure
