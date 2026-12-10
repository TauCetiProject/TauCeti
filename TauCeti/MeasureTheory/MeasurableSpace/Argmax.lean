/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Filter.Extr

/-!
# Measurable maximizers over a finite index set

For finitely many measurable functions `G j`, `j ∈ s`, with values in a linear order whose order
relation is closed, a maximizing index can be chosen measurably: there is a selector `σ` with
`σ ω ∈ s` maximizing `j ↦ G j ω` over `s`, whose fibres `σ ⁻¹' {j}` are measurable. The fibres
partition the space into measurable pieces on which a fixed index attains the maximum, as needed
when a supremum of finitely many functions is tested against a family supported on these pieces.
No order or measurable structure on the index type is required.

## Main results

* `TauCeti.exists_measurableSet_preimage_isMaxOn`: a maximizing index of finitely many
  measurable functions can be chosen with measurable fibres.
-/

public section

open Finset

namespace TauCeti

variable {Ω ι β : Type*} [MeasurableSpace Ω] [LinearOrder β] [TopologicalSpace β]
  [MeasurableSpace β] [OpensMeasurableSpace β] [OrderClosedTopology β] [SecondCountableTopology β]

/-- **Measurable choice of a maximizing index.** For a nonempty finite set `s` of indices and
measurable functions `G j`, `j ∈ s`, into a linear order with closed order relation, some index
`σ ω ∈ s` maximizing `j ↦ G j ω` over `s` can be chosen so that every fibre `σ ⁻¹' {j}` is
measurable. -/
theorem exists_measurableSet_preimage_isMaxOn {s : Finset ι} (hs : s.Nonempty) {G : ι → Ω → β}
    (hG : ∀ j ∈ s, Measurable (G j)) :
    ∃ σ : Ω → ι, (∀ j, MeasurableSet (σ ⁻¹' {j})) ∧
      ∀ ω, σ ω ∈ s ∧ IsMaxOn (G · ω) s (σ ω) := by
  classical
  -- Break ties by the first maximizer for an auxiliary well-order of the indices.
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  set M : Ω → Finset ι := fun ω ↦ {i ∈ s | ∀ k ∈ s, G k ω ≤ G i ω}
  have hM (ω : Ω) : (M ω).Nonempty := by
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (G · ω) hs
    exact ⟨j, mem_filter.2 ⟨hj, hmax⟩⟩
  have hMs {i : ι} (hi : i ∈ s) : Measurable fun ω ↦ ∀ k ∈ s, G k ω ≤ G i ω := by
    simp only [← Finset.mem_coe]
    exact measurableSet_setOfPred.1 <| (Finset.measurableSet_biInter s fun k hk ↦
      measurableSet_le (hG k hk) (hG i hi)).congr (by ext; simp)
  refine ⟨fun ω ↦ (M ω).min' (hM ω), fun j ↦ ?_, fun ω ↦ ?_⟩
  · have hpre : (fun ω ↦ (M ω).min' (hM ω)) ⁻¹' {j} = {ω | j ∈ M ω ∧ ∀ i ∈ M ω, j ≤ i} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        exact ⟨min'_mem _ _, fun i hi ↦ min'_le _ _ hi⟩
      · rintro ⟨hj, hle⟩
        exact le_antisymm (min'_le _ _ hj) (hle _ (min'_mem _ _))
    rw [hpre]
    by_cases hj : j ∈ s
    · simp only [M, mem_filter, and_imp, hj, true_and]
      refine measurableSet_setOfPred.2 ((hMs hj).and ?_)
      have hset : {ω | ∀ i ∈ s, (∀ k ∈ s, G k ω ≤ G i ω) → j ≤ i} =
          ⋂ i ∈ (s : Set ι), {ω | (∀ k ∈ s, G k ω ≤ G i ω) → j ≤ i} := by
        ext; simp
      refine measurableSet_setOfPred.1 (hset ▸ Finset.measurableSet_biInter s fun i hi ↦ ?_)
      exact measurableSet_setOfPred.2 ((hMs hi).imp measurable_const)
    · simp [M, hj]
  · have h := mem_filter.1 ((M ω).min'_mem (hM ω))
    exact ⟨h.1, fun k hk ↦ h.2 k hk⟩

end TauCeti
