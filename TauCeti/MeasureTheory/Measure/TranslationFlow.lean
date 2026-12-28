/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Topology.MappingSpace.TranslationFlow

/-!
# Invariant measures of the translation flow

Let a topological additive group `E` act on a space `X`. The translation flow
`(ω, x) ↦ (t +ᵥ ω, ω t +ᵥ x)` moves a path `ω` in `E` by the increment shift and a point `x` of `X`
along the path. If a measure `μ` on paths is invariant under the increment shift and a measure `ν`
on `X` is invariant under `E`, then the flow preserves the product `μ.prod ν`.

## Main results

* `TauCeti.BasedMap.measurePreserving_translationFlow`: the translation flow preserves `μ.prod ν`
  for a measure `μ` that is invariant under the increment shift and a measure `ν` that is invariant
  under translations.

## References

* L. Arnold, *Random Dynamical Systems*, Springer, 1998, Chapter 1 and Appendix A.
-/

public section

open MeasureTheory

namespace TauCeti.BasedMap

/-- The translation flow preserves the product of a measure on paths that is invariant under the
increment shift and a measure on the points that is invariant under translations. -/
theorem measurePreserving_translationFlow {T E X : Type*} [TopologicalSpace T]
    [AddMonoid T] [ContinuousAdd T] [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
    [LocallyCompactPair T E] [MeasurableSpace E] [BorelSpace E] [AddAction E X]
    [TopologicalSpace X] [ContinuousVAdd E X] [MeasurableSpace X] [MeasurableVAdd₂ E X]
    {μ : Measure (BasedMap T E 0 0)} [VAddInvariantMeasure T (BasedMap T E 0 0) μ]
    {ν : Measure X} [VAddInvariantMeasure E X ν] (t : T) :
    MeasurePreserving (translationFlow T E X t) (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (translationFlow T E X t) := by
    rw [funext (translationFlow_apply (X := X) t)]
    exact (measurable_fst.const_vadd t).prodMk
      (((measurable_eval t).comp measurable_fst).vadd measurable_snd)
  -- The rest is adapted from Mathlib's proof of `MeasureTheory.MeasurePreserving.skew_product`.
  -- That lemma assumes that `μ` and `ν` are s-finite, which is not needed here.
  by_cases hν : SFinite ν
  swap
  · -- The product with a measure that is not s-finite is `0` by definition.
    rw [Measure.prod_eq_zero_of_not_sfinite hν]
    exact ⟨hm, Measure.map_zero _⟩
  refine ⟨hm, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.prod_apply hS,
    ← (measurePreserving_vadd t μ).lintegral_comp (measurable_measure_prodMk_left hS)]
  refine lintegral_congr fun ω ↦ ?_
  -- The slice at `ω` of the preimage of `S` is a translate of the slice of `S` at `t +ᵥ ω`.
  simpa only [Set.preimage_preimage, translationFlow_apply] using
    measure_preimage_vadd ν (ω.val t) (Prod.mk (t +ᵥ ω) ⁻¹' S)

end TauCeti.BasedMap
