/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic.OpenEmbedding

/-!
# Meromorphy on a disjoint union

Meromorphy and order at an injected point can be computed on the corresponding summand.
-/

public section

open Topology

namespace TauCeti.RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X ⊕ Y → E}

/-- Meromorphy on the left summand is meromorphy of the restriction to it. -/
@[simp]
theorem meromorphicAt_sum_inl_iff {x : X} :
    MeromorphicAt f (.inl x) ↔ MeromorphicAt (f ∘ Sum.inl) x :=
  IsOpenEmbedding.inl.meromorphicAt_iff_of_chartAt_eq_lift_openEmbedding
    (ChartedSpace.sum_chartAt_inl x)

/-- Meromorphy on the right summand is meromorphy of the restriction to it. -/
@[simp]
theorem meromorphicAt_sum_inr_iff {y : Y} :
    MeromorphicAt f (.inr y) ↔ MeromorphicAt (f ∘ Sum.inr) y :=
  IsOpenEmbedding.inr.meromorphicAt_iff_of_chartAt_eq_lift_openEmbedding
    (ChartedSpace.sum_chartAt_inr y)

/-- Restricting to the left summand preserves the order at each of its points. -/
@[simp]
theorem meromorphicOrderAt_sum_inl {x : X} :
    meromorphicOrderAt f (.inl x) = meromorphicOrderAt (f ∘ Sum.inl) x :=
  IsOpenEmbedding.inl.meromorphicOrderAt_eq_of_chartAt_eq_lift_openEmbedding
    (ChartedSpace.sum_chartAt_inl x)

/-- Restricting to the right summand preserves the order at each of its points. -/
@[simp]
theorem meromorphicOrderAt_sum_inr {y : Y} :
    meromorphicOrderAt f (.inr y) = meromorphicOrderAt (f ∘ Sum.inr) y :=
  IsOpenEmbedding.inr.meromorphicOrderAt_eq_of_chartAt_eq_lift_openEmbedding
    (ChartedSpace.sum_chartAt_inr y)

end TauCeti.RiemannSurface
