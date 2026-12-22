/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measures read in a chart and in a smaller chart

Let `e₁` be a chart of a space `M` and `e` a chart whose target lies in that of `e₁` and whose
inverse agrees with that of `e₁` on its target, such as the restriction of `e₁` to an open subset of
its source. A measure `μ` on `M` reads in `e` as the restriction to the target of `e` of its
reading in `e₁` (`OpenPartialHomeomorph.map_restrict_source_eq_restrict_map_restrict_source`). So
a density of `μ` in the chart `e₁` is a density of `μ` in the chart `e` as well, smooth up to the
boundary of the target of `e` when that boundary lies in the target of `e₁`.
-/

public section

open Set MeasureTheory

namespace OpenPartialHomeomorph

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **A measure read in a smaller chart.** If the target of the chart `e` lies in that of `e₁`
and their inverses agree on it, then the reading `(μ|_{e.source}).map e` of `μ` in `e` is the
restriction to the target of `e` of its reading `(μ|_{e₁.source}).map e₁` in `e₁`. -/
theorem map_restrict_source_eq_restrict_map_restrict_source {e e₁ : OpenPartialHomeomorph M E}
    (hee₁ : e.target ⊆ e₁.target) (hsymm : EqOn e.symm e₁.symm e.target) (μ : Measure M) :
    (μ.restrict e.source).map e = ((μ.restrict e₁.source).map e₁).restrict e.target := by
  have hsrc := e.open_source.measurableSet
  have hsrc₁ := e₁.open_source.measurableSet
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply_of_aemeasurable
      (e.continuousOn.aemeasurable hsrc) hA, Measure.restrict_apply' hsrc,
    Measure.map_apply_of_aemeasurable (e₁.continuousOn.aemeasurable hsrc₁)
      (hA.inter e.open_target.measurableSet), Measure.restrict_apply' hsrc₁]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · -- `x = e⁻¹ (e x) = e₁⁻¹ (e x)` lies in the source of `e₁`, which maps it back to `e x`.
    rintro ⟨hxA, hx⟩
    have hy := e.map_source hx
    have hx₁ : e₁.symm (e x) = x := by rw [← hsymm hy, e.left_inv hx]
    have he₁x : e₁ x = e x := by conv_lhs => rw [← hx₁, e₁.right_inv (hee₁ hy)]
    exact ⟨⟨he₁x ▸ hxA, he₁x ▸ hy⟩, hx₁ ▸ e₁.map_target (hee₁ hy)⟩
  · -- `x = e₁⁻¹ (e₁ x) = e⁻¹ (e₁ x)` lies in the source of `e`, which maps it back to `e₁ x`.
    rintro ⟨⟨hxA, hy⟩, hx₁⟩
    have hx : e.symm (e₁ x) = x := by rw [hsymm hy, e₁.left_inv hx₁]
    refine ⟨?_, hx ▸ e.map_target hy⟩
    rw [← hx, e.right_inv hy]
    exact hxA

end OpenPartialHomeomorph
