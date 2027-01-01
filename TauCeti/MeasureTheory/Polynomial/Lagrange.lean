/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Measurability of Lagrange weights

The Lagrange weights `∏ᵢ (aⱼ - xᵢ) / ∏_{k ≠ j} (aⱼ - aₖ)` of a tuple of points `x` at a tuple of
nodes `a` are the residues of the rational function `∏ᵢ (X - xᵢ) / ∏ⱼ (X - aⱼ)` at distinct nodes.
This file proves that they are measurable functions of the nodes and the points together. The
numbers of nodes and of points are independent.

## Main results

* `Lagrange.measurable_nodalWeight_mul_eval_nodal`: the vector of the Lagrange weights is a jointly
  measurable function of the nodes and the points.
-/

public section

namespace Lagrange

/-- The vector of the Lagrange weights `∏ᵢ (aⱼ - xᵢ) / ∏_{k ≠ j} (aⱼ - aₖ)` is a jointly measurable
function of the nodes `a` and the points `x`. -/
theorem measurable_nodalWeight_mul_eval_nodal {ι κ K : Type*} [DecidableEq ι] [Field K]
    [MeasurableSpace K] [MeasurableSub₂ K] [MeasurableMul₂ K] [MeasurableInv K] (s : Finset ι)
    (t : Finset κ) :
    Measurable fun (z : (ι → K) × (κ → K)) (j : ι) ↦
      nodalWeight s z.1 j * (nodal t z.2).eval (z.1 j) := by
  simp only [nodalWeight, eval_nodal]
  fun_prop

end Lagrange
