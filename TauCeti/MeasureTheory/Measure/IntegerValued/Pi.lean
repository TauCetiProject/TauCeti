/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import all Mathlib.MeasureTheory.Constructions.Pi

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
  have hd : OuterMeasure.map d μ.toOuterMeasure ≤
      OuterMeasure.pi (fun _ : ι ↦ μ.toOuterMeasure) := by
    refine OuterMeasure.le_pi.2 fun s _ ↦ ?_
    rw [OuterMeasure.map_apply, coe_toOuterMeasure]
    have hsub (i : ι) : d ⁻¹' (Set.univ.pi s) ⊆ s i := fun _ hx ↦ hx i trivial
    by_cases h : μ (d ⁻¹' (Set.univ.pi s)) = 0
    · rw [h]
      exact zero_le
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (measure_mono (hsub i)).trans (Finset.single_le_prod
      (fun j _ ↦ hμ.one_le_apply (fun hj ↦ h (measure_mono_null (hsub j) hj)))
      (Finset.mem_univ i))
  refine Measure.le_iff.2 fun s hs ↦ ?_
  -- The non-exposed definition of Measure.pi is the toMeasure of OuterMeasure.pi.
  -- We need this on arbitrary measurable sets without σ-finiteness, whereas pi_pi
  -- evaluates boxes and pi_eq requires σ-finite factors.
  rw [map_apply (by fun_prop) hs, Measure.pi, toMeasure_apply _ _ hs]
  simpa only [OuterMeasure.map_apply, coe_toOuterMeasure, d] using hd s

end MeasureTheory.Measure
