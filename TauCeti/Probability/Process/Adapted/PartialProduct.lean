/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted

/-!
# Partial products of an adapted process

If the process `u` is adapted to a filtration, then so are its partial products
`∏ j ≤ i, u j` and its partial sums `∑ j ≤ i, u j`.

## Main results

* `MeasureTheory.Adapted.prod_Iic`, `MeasureTheory.Adapted.sum_Iic`.
-/

public section

namespace MeasureTheory

/-- The partial products `∏ j ≤ i, u j` of an adapted process `u` form an adapted process. -/
@[to_additive /-- The partial sums `∑ j ≤ i, u j` of an adapted process `u` form an adapted
process. -/]
theorem Adapted.prod_Iic {Ω ι M : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    [LocallyFiniteOrderBot ι] [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    {ℱ : Filtration ι m} {u : ι → Ω → M} (hu : Adapted ℱ u) :
    Adapted ℱ fun i ω ↦ ∏ j ∈ Finset.Iic i, u j ω := fun _ ↦
  Finset.measurable_fun_prod _ fun _ hj ↦ hu.measurable_le (Finset.mem_Iic.1 hj)

end MeasureTheory
