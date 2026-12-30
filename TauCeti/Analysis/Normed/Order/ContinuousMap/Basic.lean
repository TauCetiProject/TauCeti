/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Continuous functions on a compact space as a normed lattice

For a compact space `X` and a normed lattice `E`, the supremum norm of `C(X, E)` is solid for the
pointwise order: `|f| ≤ |g|` implies `‖f‖ ≤ ‖g‖`. Results on normed lattices therefore apply to
`C(X, E)`, for instance to the values of positive operators between spaces of continuous functions.

A real continuous function `f` on `X` satisfies `f ≤ ‖f‖ • 1`. This is the domination hypothesis
under which a positive linear map is controlled by its value at a single element.

## Main results

* `ContinuousMap.instHasSolidNorm`: the supremum norm of `C(X, E)` is solid.
* `ContinuousMap.le_norm_smul_one`: `f ≤ ‖f‖ • 1` for `f : C(X, ℝ)`.
-/

public section

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The supremum norm on the continuous functions from a compact space to a normed lattice is solid
for the pointwise order. This follows Mathlib's `BoundedContinuousFunction.instHasSolidNorm`, the
corresponding instance for bounded continuous functions. -/
instance instHasSolidNorm {E : Type*} [NormedAddCommGroup E] [Lattice E] [TopologicalLattice E]
    [HasSolidNorm E] : HasSolidNorm C(X, E) where
  solid _ g h := (norm_le _ (norm_nonneg g)).2 fun x ↦
    (norm_le_norm_of_abs_le_abs (by simpa only [abs_apply] using le_def.1 h x)).trans
      (g.norm_coe_le_norm x)

/-- Every real continuous function on a compact space lies below the constant function with value
its supremum norm. -/
theorem le_norm_smul_one (f : C(X, ℝ)) : f ≤ ‖f‖ • 1 :=
  le_def.2 fun x ↦ by simpa using f.apply_le_norm x

end ContinuousMap
