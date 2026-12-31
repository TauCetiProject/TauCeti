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
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  have (a : α) : SigmaFinite (κ a) := ⟨⟨⟨W, fun _ ↦ trivial, hf a, hu⟩⟩⟩
  -- Partition by the first coordinate so the diagonal has finite mass on each piece.
  let B (n : ℕ) := C ∩ (fun x : Fin 2 → S ↦ x 0) ⁻¹' W n
  have hB (n : ℕ) : MeasurableSet (B n) := hC.inter (measurable_pi_apply 0 (hm n))
  have hd : ∀ n, MeasurableSet (disjointed B n) := .disjointed hB
  have hsum (a : α) : (κ a).factorialMeasure 2 C =
      ∑' n, (κ a).factorialMeasure 2 (disjointed B n) := by
    rw [← measure_iUnion (disjoint_disjointed B) hd, iUnion_disjointed]
    simp only [B, ← inter_iUnion, ← preimage_iUnion, hu, preimage_univ, inter_univ]
  simp_rw [hsum]
  refine Measurable.tsum fun n ↦ ?_
  have hdiag : MeasurableSet ((fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' disjointed B n) :=
    measurableSet_preimage (by fun_prop) (hd n)
  have hfin (a : α) : κ a ((fun x _ ↦ x) ⁻¹' disjointed B n) ≠ ∞ :=
    ((measure_mono (s := (fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' disjointed B n)
      fun _ hx ↦ (disjointed_subset B n hx).2).trans_lt (hf a n)).ne
  simp_rw [fun a ↦ ENNReal.eq_sub_of_add_eq (hfin a)
    ((hi a).factorialMeasure_two_add_preimage (hd n)), ← Kernel.prod_apply]
  exact ((κ ×ₖ κ).measurable_coe
    (MeasurableEquiv.finTwoArrow.symm.measurable (hd n))).sub (κ.measurable_coe hdiag)

end ProbabilityTheory.Kernel
