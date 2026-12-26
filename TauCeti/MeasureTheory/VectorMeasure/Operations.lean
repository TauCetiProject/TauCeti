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
idempotence of `MeasureTheory.VectorMeasure.restrict` and the fact that a restriction to a
measurable set is pushed forward from the subtype. A vector measure all of whose values lie in
a submodule is also a vector measure with values in that submodule
(`MeasureTheory.VectorMeasure.codRestrict`); this is how a vector measure with separable range is
regarded as a measure in a separable space.

## Main declarations

* `MeasureTheory.VectorMeasure.mapRangeL_apply`: `mapRangeL f v s = f (v s)`.
* `MeasureTheory.VectorMeasure.restrict_idem`: `(v.restrict s).restrict s = v.restrict s`.
* `MeasureTheory.VectorMeasure.exists_map_subtypeVal_eq_restrict`: for measurable `s`, the
  restriction `v.restrict s` is the push-forward of a vector measure on the subtype `s`.
* `MeasureTheory.VectorMeasure.apply_eq_apply_image_of_map_eq_restrict`: if `ν.map e` is the
  restriction of `v` to a measurable set containing the range of a measurable embedding `e`, then
  `ν s = v (e '' s)` for every `s`.
* `MeasureTheory.VectorMeasure.codRestrict`: a vector measure with values in a submodule `p`,
  regarded as a `p`-valued vector measure, with the elimination lemma
  `MeasureTheory.VectorMeasure.mapRange_codRestrict` and
  `MeasureTheory.VectorMeasure.codRestrict_eq_zero_iff`.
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

/-- The restriction of a vector measure to a measurable set `s` is the push-forward along the
inclusion of `s` of a vector measure on the subtype `s`. -/
theorem exists_map_subtypeVal_eq_restrict (v : VectorMeasure α M) {s : Set α}
    (hs : MeasurableSet s) : ∃ ν : VectorMeasure s M, ν.map ((↑) : s → α) = v.restrict s := by
  rcases isEmpty_or_nonempty s with hempty | ⟨⟨x₀⟩⟩
  · refine ⟨0, ?_⟩
    rw [map_zero, Set.isEmpty_coe_sort.1 hempty, restrict_empty]
  -- Read `v.restrict s` on the subtype through a measurable map `g : α → s` that is the identity
  -- on `s`.
  classical
  let g : α → s := fun x => if h : x ∈ s then ⟨x, h⟩ else x₀
  have hg : Measurable g := Measurable.dite (f := id) measurable_id measurable_const hs
  have hval : Measurable ((↑) : s → α) := measurable_subtypeVal
  refine ⟨(v.restrict s).map g, ?_⟩
  ext t ht
  rw [map_apply _ hval ht, map_apply _ hg (hval ht), restrict_apply _ hs (hg (hval ht)),
    restrict_apply _ hs ht]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [g, hx]

/-- If the push-forward of `ν` along a measurable embedding `e` is the restriction of `v` to a
measurable set `t` containing the range of `e`, then `ν` gives every set `s` the value that `v`
gives its image `e '' s`. -/
theorem apply_eq_apply_image_of_map_eq_restrict {β : Type*} [MeasurableSpace β]
    {ν : VectorMeasure α M} {v : VectorMeasure β M} {e : α → β} {t : Set β}
    (he : MeasurableEmbedding e) (ht : MeasurableSet t) (hrange : Set.range e ⊆ t)
    (h : ν.map e = v.restrict t) (s : Set α) : ν s = v (e '' s) := by
  by_cases hs : MeasurableSet s
  · have hs' := he.measurableSet_image.2 hs
    have h' := congr($h (e '' s))
    rwa [map_apply _ he.measurable hs', he.injective.preimage_image, restrict_apply _ ht hs',
      Set.inter_eq_left.2 ((Set.image_subset_range e s).trans hrange)] at h'
  · rw [not_measurable _ hs, not_measurable _ (mt he.measurableSet_image.1 hs)]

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
with values in `p`. -/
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

/-- Composing `codRestrict` with the inclusion of `p` recovers the original vector measure. -/
@[simp]
theorem mapRange_codRestrict (v : VectorMeasure α M) (p : Submodule R M) (h : ∀ s, v s ∈ p) :
    (v.codRestrict p h).mapRange p.subtype.toAddMonoidHom
      -- The `show` gives the continuity proof the literal type `mapRange` expects. Supplying
      -- `p.subtypeL.continuous` directly leaves a proof of `Continuous ⇑p.subtypeL`, which is only
      -- defeq to it, and `rw [mapRange_apply]` then fails on a motive that is not type-correct.
      (show Continuous p.subtype.toAddMonoidHom from continuous_subtypeVal) = v := by
  ext s -
  rfl

/-- A vector measure regarded as a measure in a submodule containing its values is zero exactly
when the original measure is zero. -/
@[simp]
theorem codRestrict_eq_zero_iff {v : VectorMeasure α M} {p : Submodule R M} {h : ∀ s, v s ∈ p} :
    v.codRestrict p h = 0 ↔ v = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [← mapRange_codRestrict v p h, h0]
    exact mapRange_zero _
  · ext s -
    simp [h0]

end CodRestrict

end MeasureTheory.VectorMeasure
