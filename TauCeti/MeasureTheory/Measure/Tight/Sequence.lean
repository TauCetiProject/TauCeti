/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Compactness.NhdsKer
import Mathlib.Topology.Sets.VietorisTopology
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Topology.Bases

/-!
# Tightness of a family of measures and of its sequences

On a second-countable space, in particular on a Polish space, a set of measures is tight as soon as
every sequence of its members is. So a criterion for the tightness of sequences of measures applies
to families indexed by an arbitrary type. The measures need not be finite, the σ-algebra need not
be related to the topology, and the space need not be metrizable.

## Main results

* `TauCeti.isTightMeasureSet_iff_forall_seq`: a set of measures is tight if and only if every
  sequence of its members is.
* `TauCeti.isTightMeasureSet_range_iff_forall_seq`: the same for an indexed family of measures and
  its sequences of indices.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {β : Type*} [MeasurableSpace β] [TopologicalSpace β] [SecondCountableTopology β]

/-- **Tightness is a property of sequences.** On a second-countable space, a set of measures is
tight if and only if every sequence of its members, repetitions allowed, is tight. -/
theorem isTightMeasureSet_iff_forall_seq {S : Set (Measure β)} :
    IsTightMeasureSet S ↔ ∀ μ : ℕ → Measure β, (∀ n, μ n ∈ S) → IsTightMeasureSet (range μ) := by
  refine ⟨fun h μ hμ ↦ h.subset (range_subset_iff.2 hμ), fun h ↦ ?_⟩
  by_contra hS
  simp only [isTightMeasureSet_iff_exists_isCompact_measure_compl_le, forall_mem_range] at h hS
  push Not at hS
  obtain ⟨η, hη, hS⟩ := hS
  -- Each compact set `K` has an open neighbourhood `U K` whose complement has measure more than `η`
  -- for some measure `μ K` of `S`: the intersection `nhdsKer K` of the neighbourhoods of `K` is
  -- compact, so its complement has measure more than `η` for some `μ K`, and `μ K` is continuous
  -- from below.
  have hex (K : Compacts β) : ∃ μ ∈ S, ∃ U, IsOpen U ∧ (K : Set β) ⊆ U ∧ η < μ Uᶜ := by
    obtain ⟨μ, hμS, hμ⟩ := hS _ K.isCompact.nhdsKer
    have := K.isCompact.isCountablyGenerated_nhdsSet
    simp only [nhdsKer, measure_compl_ker, lt_iSup_iff] at hμ
    obtain ⟨V, hV, hμV⟩ := hμ
    obtain ⟨U, hU, hKU, hUV⟩ := mem_nhdsSet_iff_exists.1 hV
    exact ⟨μ, hμS, U, hU, hKU, hμV.trans_le (measure_mono (compl_subset_compl.2 hUV))⟩
  choose μ hμS U hUo hKU hμU using hex
  -- The compact sets with the Vietoris topology form a second-countable space, so countably many
  -- `K n` are such that every compact set is contained in some `U (K n)`.
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds fun K : Compacts β ↦
    (Compacts.isOpen_subsets_of_isOpen (hUo K)).mem_nhds (hKU K)
  simp only [eq_univ_iff_forall, mem_iUnion₂, exists_prop, mem_ofPred_eq] at hsU
  obtain ⟨K, rfl⟩ := hs.exists_eq_range ((hsU ⊥).imp fun _ hK ↦ hK.1)
  obtain ⟨L, hL, hμL⟩ := h (fun n ↦ μ (K n)) (fun n ↦ hμS _) η hη
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hsU ⟨L, hL⟩
  exact ((hμU (K n)).trans_le ((measure_mono (compl_subset_compl.2 hn)).trans (hμL n))).false

/-- On a second-countable space, a family of measures indexed by an arbitrary type is tight if and
only if it is tight along every sequence of indices, repetitions allowed. -/
theorem isTightMeasureSet_range_iff_forall_seq {ι : Type*} {μ : ι → Measure β} :
    IsTightMeasureSet (range μ) ↔ ∀ i : ℕ → ι, IsTightMeasureSet (range fun n ↦ μ (i n)) := by
  refine isTightMeasureSet_iff_forall_seq.trans
    ⟨fun h i ↦ h _ fun n ↦ mem_range_self _, fun h ν hν ↦ ?_⟩
  choose i hi using hν
  simpa only [hi] using h i

end TauCeti
