/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Diagonal domination for integer-valued measures

For an integer-valued measure `μ` and a nonempty finite index type `ι`, the diagonal image of
`μ` in `ι → X` is bounded by `Measure.pi fun _ : ι ↦ μ` (`IsIntegerValued.map_diag_le_pi`).
For σ-finite `μ` this makes the subtraction of the diagonal in the second factorial power exact.

On a box the mass of its diagonal is bounded by the mass of each side. Each nonzero
side has mass at least one, so the product of the side masses also bounds the diagonal.
-/

public section

namespace MeasureTheory.Measure

/-- The diagonal image of an integer-valued measure is dominated by any nonempty finite power. -/
theorem IsIntegerValued.map_diag_le_pi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [Fintype ι] [Nonempty ι] (hμ : μ.IsIntegerValued) :
    μ.map (fun x (_ : ι) ↦ x) ≤ Measure.pi fun _ ↦ μ := by
  let d : X → ι → X := fun x _ ↦ x
  refine Measure.le_pi.2 fun s hs ↦ ?_
  rw [map_apply (by fun_prop) (.univ_pi hs)]
  have hsub (i : ι) : d ⁻¹' (Set.univ.pi s) ⊆ s i := fun _ hx ↦ hx i trivial
  by_cases h : μ (d ⁻¹' (Set.univ.pi s)) = 0
  · rw [h]
    exact zero_le
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (measure_mono (hsub i)).trans (Finset.single_le_prod
    (fun j _ ↦ hμ.one_le_apply (fun hj ↦ h (measure_mono_null (hsub j) hj)))
    (Finset.mem_univ i))

end MeasureTheory.Measure
