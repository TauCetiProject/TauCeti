/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Measures on a disjoint union

A measure on `α ⊕ β` is the same as a pair of measures, one on `α` and one on `β`: the pair
`(μ, ν)` corresponds to `μ.map Sum.inl + ν.map Sum.inr`, and the measures on the summands are
recovered by pulling back along `Sum.inl` and `Sum.inr`. The correspondence is measurable in both
directions for the evaluation σ-algebras, so a pair of random measures can be treated as one random
measure.

## Main declarations

* `MeasureTheory.Measure.comap_inl_map_inl_add_map_inr`,
  `MeasureTheory.Measure.comap_inr_map_inl_add_map_inr`,
  `MeasureTheory.Measure.map_inl_comap_add_map_inr_comap`: the two constructions are inverse.
* `MeasureTheory.Measure.prodMeasurableEquivSumType`: the measurable equivalence
  `Measure α × Measure β ≃ᵐ Measure (α ⊕ β)`.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The restriction to the first summand of the sum of `μ` on `α` and `ν` on `β` is `μ`. -/
@[simp]
theorem comap_inl_map_inl_add_map_inr (μ : Measure α) (ν : Measure β) :
    (μ.map Sum.inl + ν.map Sum.inr).comap Sum.inl = μ := by
  ext s _
  rw [MeasurableEmbedding.inl.comap_apply, add_apply, MeasurableEmbedding.inl.map_apply,
    MeasurableEmbedding.inr.map_apply, preimage_image_eq _ Sum.inl_injective,
    preimage_inr_image_inl, measure_empty, add_zero]

/-- The restriction to the second summand of the sum of `μ` on `α` and `ν` on `β` is `ν`. -/
@[simp]
theorem comap_inr_map_inl_add_map_inr (μ : Measure α) (ν : Measure β) :
    (μ.map Sum.inl + ν.map Sum.inr).comap Sum.inr = ν := by
  ext s _
  rw [MeasurableEmbedding.inr.comap_apply, add_apply, MeasurableEmbedding.inl.map_apply,
    MeasurableEmbedding.inr.map_apply, preimage_image_eq _ Sum.inr_injective,
    preimage_inl_image_inr, measure_empty, zero_add]

/-- A measure on `α ⊕ β` is the sum of the pushforwards of its restrictions to the summands. -/
@[simp]
theorem map_inl_comap_add_map_inr_comap (ξ : Measure (α ⊕ β)) :
    (ξ.comap Sum.inl).map Sum.inl + (ξ.comap Sum.inr).map Sum.inr = ξ := by
  rw [MeasurableEmbedding.inl.map_comap, MeasurableEmbedding.inr.map_comap, ← compl_range_inl,
    restrict_add_restrict_compl MeasurableEmbedding.inl.measurableSet_range]

/-- **Pairs of measures are measures on the disjoint union**: `(μ, ν)` corresponds to
`μ.map Sum.inl + ν.map Sum.inr`, measurably in both directions. -/
noncomputable def prodMeasurableEquivSumType : Measure α × Measure β ≃ᵐ Measure (α ⊕ β) where
  toFun p := p.1.map Sum.inl + p.2.map Sum.inr
  invFun ξ := (ξ.comap Sum.inl, ξ.comap Sum.inr)
  left_inv p := by simp
  right_inv ξ := by simp
  measurable_toFun := ((measurable_map _ measurable_inl).comp measurable_fst).add
    ((measurable_map _ measurable_inr).comp measurable_snd)
  measurable_invFun := (measurable_comap .inl).prodMk (measurable_comap .inr)

@[simp]
theorem prodMeasurableEquivSumType_apply (p : Measure α × Measure β) :
    prodMeasurableEquivSumType p = p.1.map Sum.inl + p.2.map Sum.inr := (rfl)

@[simp]
theorem prodMeasurableEquivSumType_symm_apply (ξ : Measure (α ⊕ β)) :
    prodMeasurableEquivSumType.symm ξ = (ξ.comap Sum.inl, ξ.comap Sum.inr) := (rfl)

end MeasureTheory.Measure
