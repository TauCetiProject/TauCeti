/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Operations on vector measures

The evaluation lemma for `MeasureTheory.VectorMeasure.mapRangeL`, the vector measure obtained by
applying a continuous linear map to the values of a vector measure, same-set idempotence of
`MeasureTheory.VectorMeasure.restrict`, and codomain restriction of a vector measure to a
submodule.

## Main declarations

* `MeasureTheory.VectorMeasure.mapRangeL_apply`: `mapRangeL f v s = f (v s)`.
* `MeasureTheory.VectorMeasure.restrict_idem`: `(v.restrict s).restrict s = v.restrict s`.
* `MeasureTheory.VectorMeasure.codRestrict`: restrict the codomain of `v` to a submodule containing
  all measurable-set values of `v`, with `MeasureTheory.VectorMeasure.coe_codRestrict_apply`.
-/

public section

namespace MeasureTheory.VectorMeasure

section

variable {α M : Type*} [MeasurableSpace α] [AddCommMonoid M] [TopologicalSpace M]

/-- Restricting a vector measure twice to the same set is idempotent. -/
@[simp]
theorem restrict_idem (v : VectorMeasure α M) (s : Set α) :
    (v.restrict s).restrict s = v.restrict s := by
  by_cases hs : MeasurableSet s
  · rw [restrict_restrict v hs hs, Set.inter_self]
  · simp [restrict_not_measurable, hs]

end

section CodRestrict

variable {α M R : Type*} [MeasurableSpace α] [Semiring R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M]

/-- Restrict the codomain of a vector measure `v` to a submodule `E` containing every value of `v`
on measurable sets. -/
def codRestrict (v : VectorMeasure α M) (E : Submodule R M)
    (hv : ∀ s, MeasurableSet s → v s ∈ E) : VectorMeasure α E where
  measureOf' s :=
    ⟨v s, by
      by_cases hs : MeasurableSet s
      · exact hv s hs
      · rw [v.not_measurable hs]
        exact E.zero_mem⟩
  empty' := Subtype.ext v.empty
  not_measurable' s hs := Subtype.ext (v.not_measurable hs)
  m_iUnion' f hf hfd := by
    rw [HasSum, Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    simpa [HasSum, Function.comp_def, Submodule.coe_sum] using v.hasSum_of_disjoint_iUnion hf hfd

/-- Coercing the value of `v.codRestrict E hv` back to `M` recovers `v`. -/
@[simp]
theorem coe_codRestrict_apply (v : VectorMeasure α M) (E : Submodule R M)
    (hv : ∀ s, MeasurableSet s → v s ∈ E) (s : Set α) :
    (v.codRestrict E hv s : M) = v s := by
  dsimp only [codRestrict]
  rfl

end CodRestrict

variable {α M N R : Type*} [MeasurableSpace α] [Semiring R]
  [TopologicalSpace M] [AddCommMonoid M] [Module R M] [ContinuousAdd M] [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommMonoid N] [Module R N] [ContinuousAdd N] [ContinuousConstSMul R N]

@[simp]
theorem mapRangeL_apply (f : M →L[R] N) (v : VectorMeasure α M) (s : Set α) :
    mapRangeL f v s = f (v s) :=
  rfl

end MeasureTheory.VectorMeasure
