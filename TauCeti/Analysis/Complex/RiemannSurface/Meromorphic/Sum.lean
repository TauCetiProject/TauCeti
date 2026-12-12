/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic

/-!
# Meromorphy on a disjoint union

The preferred chart at a point of either summand reads a function in the same coordinates
as its restriction to that summand. Thus both meromorphy and order can be computed after
restriction, without any compatibility assumption on the atlas.
-/

public section

namespace TauCeti.RiemannSurface

variable {X Y E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : X ⊕ Y → E}

/-- Meromorphy on the left summand is meromorphy of the restriction to it. -/
theorem meromorphicAt_sum_inl_iff {x : X} :
    MeromorphicAt f (.inl x) ↔ MeromorphicAt (f ∘ Sum.inl) x := by
  rw [meromorphicAt_def, meromorphicAt_def, sum_chartAt_inl_apply, ChartedSpace.sum_chartAt_inl,
    OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_assoc]

/-- Meromorphy on the right summand is meromorphy of the restriction to it. -/
theorem meromorphicAt_sum_inr_iff {y : Y} :
    MeromorphicAt f (.inr y) ↔ MeromorphicAt (f ∘ Sum.inr) y := by
  rw [meromorphicAt_def, meromorphicAt_def, sum_chartAt_inr_apply, ChartedSpace.sum_chartAt_inr,
    OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_assoc]

/-- Restricting to the left summand preserves the order at each of its points. -/
theorem meromorphicOrderAt_sum_inl {x : X} :
    meromorphicOrderAt f (.inl x) = meromorphicOrderAt (f ∘ Sum.inl) x := by
  rw [meromorphicOrderAt_def, meromorphicOrderAt_def, sum_chartAt_inl_apply,
    ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_symm,
    Function.comp_assoc]

/-- Restricting to the right summand preserves the order at each of its points. -/
theorem meromorphicOrderAt_sum_inr {y : Y} :
    meromorphicOrderAt f (.inr y) = meromorphicOrderAt (f ∘ Sum.inr) y := by
  rw [meromorphicOrderAt_def, meromorphicOrderAt_def, sum_chartAt_inr_apply,
    ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_symm,
    Function.comp_assoc]

end TauCeti.RiemannSurface
