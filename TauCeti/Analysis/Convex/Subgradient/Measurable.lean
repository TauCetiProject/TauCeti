/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Measurable selections of subgradients

A real convex function on a finite-dimensional real inner product space with its Borel σ-algebra
has a Borel measurable selection of subgradients
(`ConvexOn.exists_measurable_forall_add_inner_le`). This is the Kuratowski–Ryll-Nardzewski
selection theorem, in the form `IsClosed.exists_measurable_forall_mem`, applied to the closed graph
of the subdifferential (`Continuous.isClosed_setOf_forall_add_inner_le`), whose fibres are nonempty
(`ConvexOn.exists_forall_add_inner_le`). Such selections are used to build transport plans out of
subgradients of convex functions.

## Main statements

* `ConvexOn.exists_measurable_forall_add_inner_le` — a Borel measurable selection of subgradients
  of a real convex function.
-/

public section

namespace TauCeti

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Measurable subgradient selections.** A real convex function `u` on a finite-dimensional real
inner product space with its Borel σ-algebra has a Borel measurable selection of subgradients: a
measurable `T` with `u x + ⟪y - x, T x⟫ ≤ u y` for all `x` and `y`. -/
theorem _root_.ConvexOn.exists_measurable_forall_add_inner_le {u : E → ℝ}
    (hu : ConvexOn ℝ univ u) :
    ∃ T : E → E, Measurable T ∧ ∀ x y, u x + inner ℝ (y - x) (T x) ≤ u y :=
  (continuousOn_univ.1 (hu.continuousOn isOpen_univ)).isClosed_setOf_forall_add_inner_le
    |>.exists_measurable_forall_mem fun x =>
      (hu.exists_forall_add_inner_le isOpen_univ (mem_univ x)).imp fun _ hp y => hp y (mem_univ y)

end TauCeti
