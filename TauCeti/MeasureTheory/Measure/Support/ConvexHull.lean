/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Support
-- Proof-only: a supporting hyperplane at a point outside the interior of a convex set.
import TauCeti.Analysis.Convex.Separation

/-!
# Separating a point from the convex hull of the support of a measure

Let `ν` be a nonzero measure on a finite-dimensional real inner product space. A point `t` outside
the interior of the convex hull of the topological support of `ν` lies on a supporting hyperplane
of that convex hull, so a nonzero direction `u` bounds `ν`-almost every point by `t`:
`⟪u, x⟫ ≤ ⟪u, t⟫`.

## Main results

* `MeasureTheory.Measure.exists_ne_zero_ae_inner_le_of_notMem_interior_convexHull_support`: a
  point outside the interior of the convex hull of the support is separated from `ν` almost
  everywhere.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `t` outside the interior of the convex hull of the support of a nonzero measure `ν` is
separated from `ν` by a nonzero direction `u`: `⟪u, x⟫ ≤ ⟪u, t⟫` for `ν`-almost every `x`. -/
theorem exists_ne_zero_ae_inner_le_of_notMem_interior_convexHull_support
    [FiniteDimensional ℝ E] [MeasurableSpace E] (ν : Measure E) (hne : ν ≠ 0) {t : E}
    (ht : t ∉ interior (convexHull ℝ ν.support)) :
    ∃ u : E, u ≠ 0 ∧ ∀ᵐ x ∂ν, ⟪u, x⟫ ≤ ⟪u, t⟫ := by
  obtain ⟨u, hu0, hu⟩ := (convex_convexHull ℝ _).exists_ne_zero_forall_closure_inner_sub_nonpos
    ((nonempty_support hne).mono (subset_convexHull ℝ _)) ht
  refine ⟨u, hu0, ?_⟩
  filter_upwards [support_mem_ae (μ := ν)] with x hx
  have := hu x (subset_closure (subset_convexHull ℝ _ hx))
  rwa [inner_sub_left, sub_nonpos, real_inner_comm u x, real_inner_comm u t] at this

end MeasureTheory.Measure
