/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The chart of a quadric at a finite place

At a finite place with ring of integers `O` (`TauCeti.HermitianPlace.IsFinitePlace`), the chart
`TauCeti.HermitianPlace.quadricChart` of the quadric `h(v, v) = δ⁻¹β` takes integral parameters
whose first coordinate is a unit of `O` to integral vectors.

## Main results

* `TauCeti.HermitianPlace.IsFinitePlace.quadricChart_mem`: integrality of the chart, for an integral
  form and an integral `β`.

## Attribution

Adapted from the lemmas before `New.Floors.IntegralPlace.exists_measure_floorGroup_top` in
`src/New/Spanning/Frames/StandardLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MeasureTheory

namespace TauCeti.HermitianPlace

variable {A ι : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] [Fintype ι] [DecidableEq ι] {P : HermitianPlace A}
  {O : Subring A}

/-- At a finite place, the chart of the quadric `h(v, v) = δ⁻¹β` is integral at integral parameters
whose first coordinate is a unit of `O`, for an integral form and an integral `β`. -/
theorem IsFinitePlace.quadricChart_mem (hP : P.IsFinitePlace O)
    {J : Matrix ι ι A} (hJ : J ∈ O.matrix) {β : skewAdjoint A} (hβ : (β : A) ∈ O)
    {p : A × (ι → A) × skewAdjoint A} (ht : p.1 ∈ O) (ht' : Ring.inverse p.1 ∈ O)
    (hw : ∀ i, p.2.1 i ∈ O) (ha : (p.2.2 : A) ∈ O) (i : SplitIndex 1 ι) :
    P.quadricChart J β p i ∈ O := by
  rcases i with i | i | i
  · rw [quadricChart_inl, Ring.inverse_star]
    exact O.add_mem (O.mul_mem (O.mul_mem (hP.star_mem _ ht') hP.τ_mem)
      (O.sub_mem (O.mul_mem hP.δ_inv_mem hβ)
        (star_dotProduct_mulVec_mem hP.star_mem (Subring.mem_matrix.1 hJ) hw hw)))
      (O.mul_mem ht ha)
  · simpa using hw i
  · simpa using ht

end TauCeti.HermitianPlace
