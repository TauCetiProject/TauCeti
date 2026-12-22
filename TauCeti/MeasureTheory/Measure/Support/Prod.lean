/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Topological support of a product of two measures

The topological support of the product of two measures is the product of their supports. This is
the binary counterpart of `MeasureTheory.Measure.support_pi`.
-/

public section

open Set Topology

namespace MeasureTheory.Measure

/-- The support of the product of two measures, the second of them s-finite, is the product of
their supports. No compatibility between the topologies and measurable structures is needed. -/
@[simp]
theorem support_prod {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    (μ.prod ν).support = μ.support ×ˢ ν.support := by
  ext ⟨x, y⟩
  simp only [mem_prod, mem_support_iff_forall]
  refine ⟨fun h ↦ ⟨fun U hU ↦ ?_, fun V hV ↦ ?_⟩, fun ⟨hx, hy⟩ W hW ↦ ?_⟩
  · have hpos := h _ (prod_mem_nhds hU Filter.univ_mem)
    rw [prod_prod] at hpos
    exact (CanonicallyOrderedAdd.mul_pos.1 hpos).1
  · have hpos := h _ (prod_mem_nhds Filter.univ_mem hV)
    rw [prod_prod] at hpos
    exact (CanonicallyOrderedAdd.mul_pos.1 hpos).2
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    refine lt_of_lt_of_le ?_ (measure_mono hUV)
    rw [prod_prod]
    exact CanonicallyOrderedAdd.mul_pos.2 ⟨hx U hU, hy V hV⟩

end MeasureTheory.Measure
