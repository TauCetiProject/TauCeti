/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.MeasureTheory.Measure.RadonProbability.Basic

/-!
# Invariant Radon probabilities and invariant probability measures

For a continuous map `f` of a compact Hausdorff space, a Radon probability `μ` is invariant in the
sense of `TauCeti.RadonProbability.map` exactly when its underlying probability measure lies in
the map-level set `TauCeti.invariantProbabilities f`
(`TauCeti.RadonProbability.map_eq_iff_mem_invariantProbabilities`). On a compact metrizable space,
where every Borel probability is Radon, the homeomorphism
`TauCeti.RadonProbability.homeomorphProbabilityMeasure` carries the invariant Radon probabilities
onto `TauCeti.invariantProbabilities f`
(`TauCeti.RadonProbability.image_homeomorphProbabilityMeasure_setOf_map_eq`).
-/

public section

open MeasureTheory Set

namespace TauCeti

namespace RadonProbability

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [T2Space X]

/-- A Radon probability is invariant under a continuous map exactly when its underlying
probability measure is an invariant probability measure of the map. -/
theorem map_eq_iff_mem_invariantProbabilities (f : C(X, X)) (μ : RadonProbability X) :
    map f μ = μ ↔ μ.toProbabilityMeasure ∈ invariantProbabilities f := by
  rw [mem_invariantProbabilities, coe_toProbabilityMeasure]
  constructor
  · intro h
    refine ⟨f.continuous.measurable, ?_⟩
    rw [← toMeasure_map, h]
  · intro h
    exact ext (by rw [toMeasure_map, h.map_eq])

/-- **Invariant probabilities of a compact metrizable system.** On a compact metrizable space the
homeomorphism between Radon and Borel probabilities carries the invariant Radon probabilities of
a continuous map onto its invariant probability measures. -/
theorem image_homeomorphProbabilityMeasure_setOf_map_eq
    [TopologicalSpace.PseudoMetrizableSpace X] (f : C(X, X)) :
    homeomorphProbabilityMeasure '' {μ : RadonProbability X | map f μ = μ} =
      invariantProbabilities f := by
  ext ν
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    rw [homeomorphProbabilityMeasure_apply]
    exact (map_eq_iff_mem_invariantProbabilities f μ).1 hμ
  · intro hν
    refine ⟨homeomorphProbabilityMeasure.symm ν, ?_,
      homeomorphProbabilityMeasure.apply_symm_apply ν⟩
    rw [mem_ofPred_eq, map_eq_iff_mem_invariantProbabilities, ← homeomorphProbabilityMeasure_apply,
      homeomorphProbabilityMeasure.apply_symm_apply]
    exact hν

end RadonProbability

end TauCeti
