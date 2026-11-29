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
applying a continuous linear map to the values of a vector measure, together with same-set
idempotence of `MeasureTheory.VectorMeasure.restrict`. A vector measure all of whose values lie in
a submodule is also a vector measure with values in that submodule
(`MeasureTheory.VectorMeasure.codRestrict`); this is how a vector measure with separable range is
regarded as a measure in a separable space.

## Main declarations

* `MeasureTheory.VectorMeasure.mapRangeL_apply`: `mapRangeL f v s = f (v s)`.
* `MeasureTheory.VectorMeasure.restrict_idem`: `(v.restrict s).restrict s = v.restrict s`.
* `MeasureTheory.VectorMeasure.codRestrict`: a vector measure with values in a submodule `p`,
  regarded as a `p`-valued vector measure.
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

section

variable {α M N R : Type*} [MeasurableSpace α] [Semiring R]
  [TopologicalSpace M] [AddCommMonoid M] [Module R M] [ContinuousAdd M] [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommMonoid N] [Module R N] [ContinuousAdd N] [ContinuousConstSMul R N]

@[simp]
theorem mapRangeL_apply (f : M →L[R] N) (v : VectorMeasure α M) (s : Set α) :
    mapRangeL f v s = f (v s) :=
  rfl

end

section CodRestrict

variable {α M R : Type*} [MeasurableSpace α] [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M]

/-- A vector measure all of whose values lie in the submodule `p`, regarded as a vector measure
with values in `p`. Countable additivity transfers because the inclusion of `p` is an inducing
additive map. -/
def codRestrict (v : VectorMeasure α M) (p : Submodule R M) (h : ∀ s, v s ∈ p) :
    VectorMeasure α p where
  measureOf' s := ⟨v s, h s⟩
  empty' := Subtype.ext v.empty
  not_measurable' _ hs := Subtype.ext (v.not_measurable hs)
  m_iUnion' _ hf hd := (Topology.IsInducing.subtypeVal.hasSum_iff (g := p.subtype) _ _).1
    (v.m_iUnion hf hd)

@[simp]
theorem coe_codRestrict_apply (v : VectorMeasure α M) (p : Submodule R M) (h : ∀ s, v s ∈ p)
    (s : Set α) : (v.codRestrict p h s : M) = v s :=
  (rfl)

end CodRestrict

end MeasureTheory.VectorMeasure
