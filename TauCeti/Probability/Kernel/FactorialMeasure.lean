/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Basic
public import TauCeti.MeasureTheory.Measure.FactorialMeasure
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Kernel.Finite

/-!
# Second factorial powers of kernels

For an integer-valued kernel whose measures are finite on each set of a common countable
measurable cover, the second factorial power depends measurably on the parameter, even when
the total masses are infinite.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {W : ℕ → Set S}

/-- The second factorial power of an integer-valued kernel is measurable if every measure
in the family is finite on each set of a common countable measurable cover. -/
theorem measurable_factorialMeasure_two {α : Type*} [MeasurableSpace α]
    (κ : Kernel α S) (hi : ∀ a, (κ a).IsIntegerValued)
    (hm : ∀ n, MeasurableSet (W n)) (hu : ⋃ n, W n = univ)
    (hf : ∀ a n, κ a (W n) < ∞) :
    Measurable fun a ↦ (κ a).factorialMeasure 2 := by
  have := Kernel.isSFiniteKernel_of_iUnion_eq_univ κ hm hu fun a n ↦ (hf a n).ne
  have (a : α) : SigmaFinite (κ a) := ⟨⟨⟨W, fun _ ↦ trivial, hf a, hu⟩⟩⟩
  have hp : Measurable fun a ↦ Measure.pi fun _ : Fin 2 ↦ κ a := by
    simp_rw [← fun a ↦ (measurePreserving_finTwoArrow (κ a)).symm.map_eq, ← Kernel.prod_apply]
    exact (Measure.measurable_map _ MeasurableEquiv.finTwoArrow.symm.measurable).comp
      (κ ×ₖ κ).measurable
  simp_rw [Measure.factorialMeasure_two_eq_pi_sub_map]
  refine hp.measure_sub_of_iUnion_eq_univ
    ((Measure.measurable_map _ (by fun_prop)).comp κ.measurable)
    (W := fun n ↦ (fun x : Fin 2 → S ↦ x 0) ⁻¹' W n)
    (fun n ↦ measurable_pi_apply 0 (hm n)) ?_ ?_ (fun a ↦ (hi a).map_diag_le_pi)
  · rw [← preimage_iUnion, hu, preimage_univ]
  · intro a n
    rw [Measure.map_apply (by fun_prop) (measurable_pi_apply 0 (hm n))]
    exact hf a n

end ProbabilityTheory.Kernel
