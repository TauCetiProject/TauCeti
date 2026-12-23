/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Compact

/-!
# Right invariant measures carried by a closed subgroup

Let `H` be a closed subgroup and `K` a compact open subgroup of a second countable topological group
`G`. The right Haar measure of `H` that gives `H ∩ K` mass `1`, seen as a measure on `G`, is
s-finite, is carried by `H`, is invariant under right translation by `H` and gives `K` mass `1`
(`TauCeti.exists_measure_map_mul_right_eq_of_isCompact`).

## Attribution

Adapted from the first half of the proof of
`New.Floors.IntegralPlace.exists_right_invariant_measure_besselH` in
`src/New/Spanning/Frames/StandardLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
The source treats the Bessel subgroup `H` of the unitary group of a split form.
-/

public section

open MeasureTheory Measure
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Let `H` be a closed subgroup and `K` a compact open subgroup of a second countable group `G`.
There is an s-finite measure on `G`, carried by `H` and invariant under right translation by `H`,
that gives `K` mass `1`. -/
theorem exists_measure_map_mul_right_eq_of_isCompact {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) :
    ∃ η : Measure G, SFinite η ∧ η K = 1 ∧ (∀ᵐ x ∂η, x ∈ H) ∧
      ∀ s ∈ H, η.map (· * s) = η := by
  have h_emb : MeasurableEmbedding (Subtype.val : H → G) := .subtypeVal hH.measurableSet
  -- `ν` is the right Haar measure of `H` normalised on `H ∩ K`, and `η` its image in `G`
  let K₀ : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Subtype.val ⁻¹' (K : Set G), hH.isClosedEmbedding_subtypeVal.isCompact_preimage hKc⟩,
      ⟨1, (hKo.preimage continuous_subtypeVal).interior_eq.symm ▸ K.one_mem⟩⟩
  have : LocallyCompactSpace H := TopologicalSpace.PositiveCompacts.locallyCompactSpace_of_group K₀
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let ν : Measure H := (haarMeasure K₀).inv
  refine ⟨ν.map Subtype.val, inferInstance, ?_, ?_, fun s hs ↦ ?_⟩
  · have h_inv : (Subtype.val ⁻¹' (K : Set G) : Set H)⁻¹ = Subtype.val ⁻¹' (K : Set G) := by
      ext x
      simp
    rw [h_emb.map_apply, Measure.inv_apply, h_inv]
    exact haarMeasure_self
  · exact h_emb.ae_map_iff.2 (.of_forall fun x ↦ x.property)
  · have h_comp : (· * s) ∘ Subtype.val = (Subtype.val ∘ (· * ⟨s, hs⟩) : H → G) :=
      funext fun x ↦ (Subgroup.coe_mul H x ⟨s, hs⟩).symm
    rw [Measure.map_map (measurable_mul_const s) h_emb.measurable, h_comp]
    conv_rhs => rw [← map_mul_right_eq_self ν ⟨s, hs⟩]
    rw [Measure.map_map h_emb.measurable (measurable_mul_const _)]

end TauCeti
