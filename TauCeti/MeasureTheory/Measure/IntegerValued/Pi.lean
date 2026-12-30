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

On a box the mass of its diagonal is bounded by the mass of either side. Each nonzero
side has mass at least one, so the product of the side masses also bounds the diagonal.
-/

public section

namespace MeasureTheory.Measure

/-- The diagonal image of an integer-valued measure is dominated by its square. -/
theorem IsIntegerValued.map_diag_le_pi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ.IsIntegerValued) :
    μ.map (fun x (_ : Fin 2) ↦ x) ≤ Measure.pi fun _ ↦ μ := by
  let d : X → Fin 2 → X := fun x _ ↦ x
  have hd : OuterMeasure.map d μ.toOuterMeasure ≤
      OuterMeasure.pi (fun _ : Fin 2 ↦ μ.toOuterMeasure) := by
    refine OuterMeasure.le_pi.2 fun s _ ↦ ?_
    rw [OuterMeasure.map_apply, Fin.prod_univ_two, coe_toOuterMeasure]
    have hsub (i : Fin 2) : d ⁻¹' (Set.univ.pi s) ⊆ s i := fun _ hx ↦ hx i trivial
    by_cases h : μ (s 1) = 0
    · rw [measure_mono_null (hsub 1) h]
      exact zero_le
    exact (measure_mono (hsub 0)).trans
      (le_mul_of_one_le_right' (hμ.one_le_apply h))
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [map_apply (by fun_prop) hs, Measure.pi, toMeasure_apply _ _ hs]
  exact hd s

end MeasureTheory.Measure
