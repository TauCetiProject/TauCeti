/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Kernel.Randomization

/-!
# The Lindley transition kernel

In a single-server queue, the increment is the service time minus the gap to the next arrival.
The next waiting time is the sum of the current wait and the increment, reflected at zero.
`MeasureTheory.Measure.lindleyKernel` gives this transition for an independent increment of
law `m`. It uses the same pairing of state and noise as `MeasureTheory.Measure.additiveWalk`.

`MeasureTheory.Measure.bind_lindleyKernel` turns invariance into a distributional fixed point
equation for two independent variables. This formulation lets us test a proposed stationary
law without constructing the whole queue.

## References

* I. Adan and J. Resing, *Queueing Systems*, §7.5, equation (7.10), p. 68.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [Add α] [Zero α]

section Max

variable [Max α]

/-- The Lindley transition with increment measure `m`. For s-finite `m` it sends `x` to the
image of `m` under `y ↦ max (x + y) 0`, provided addition and reflection are measurable. -/
def lindleyKernel (m : Measure α) : Kernel α α :=
  (Kernel.id ×ₖ Kernel.const α m).map fun p ↦ max (p.1 + p.2) 0

/-- Pair the current state with fresh noise and reflect their sum at zero. -/
theorem lindleyKernel_def (m : Measure α) :
    m.lindleyKernel = (Kernel.id ×ₖ Kernel.const α m).map fun p ↦ max (p.1 + p.2) 0 :=
  (rfl)

instance (m : Measure α) : IsSFiniteKernel m.lindleyKernel := by
  rw [lindleyKernel_def]
  infer_instance

instance (m : Measure α) [IsFiniteMeasure m] : IsFiniteKernel m.lindleyKernel := by
  rw [lindleyKernel_def]
  infer_instance

@[simp]
theorem lindleyKernel_zero : (0 : Measure α).lindleyKernel = 0 := by
  simp [lindleyKernel_def]

/-- As for the product of measures, the kernel is zero for non-s-finite noise. -/
@[simp]
theorem lindleyKernel_of_not_sfinite {m : Measure α} (hm : ¬ SFinite m) :
    m.lindleyKernel = 0 := by
  rw [lindleyKernel_def, Kernel.prod_of_not_isSFiniteKernel_right _
    (mt Kernel.isSFiniteKernel_const.mp hm), Kernel.map_zero]

variable [MeasurableAdd₂ α] [MeasurableSup α]

/-- From a fixed state, the only randomness is the increment. -/
@[simp]
theorem lindleyKernel_apply (m : Measure α) [SFinite m] (x : α) :
    m.lindleyKernel x = m.map fun y ↦ max (x + y) 0 := by
  rw [lindleyKernel_def]
  exact Kernel.map_id_prod_const_apply m _ ((measurable_fst.add measurable_snd).sup_const 0) x

instance (m : Measure α) [IsProbabilityMeasure m] : IsMarkovKernel m.lindleyKernel := by
  rw [lindleyKernel_def]
  exact Kernel.IsMarkovKernel.map _ ((measurable_fst.add measurable_snd).sup_const 0)

/-- One step from an initial law `ν` is the law of the reflected sum under the independent
product of the initial and increment laws. -/
theorem bind_lindleyKernel (ν m : Measure α) :
    ν.bind m.lindleyKernel = (ν.prod m).map fun p ↦ max (p.1 + p.2) 0 := by
  by_cases hm : SFinite m
  · have h : ⇑m.lindleyKernel = fun x ↦ m.map fun y ↦ max (x + y) 0 :=
      funext (lindleyKernel_apply m)
    rw [h]
    exact (map_uncurry_prod_eq_bind_map ν m (f := fun x y ↦ max (x + y) 0)
      ((measurable_fst.add measurable_snd).sup_const 0).aemeasurable).symm
  · simp [lindleyKernel_of_not_sfinite hm, prod_eq_zero_of_not_sfinite hm]

end Max

variable [SemilatticeSup α] [TopologicalSpace α] [OpensMeasurableSpace α] [ClosedIciTopology α]

/-- Every transition lands in the nonnegative cone, even from a negative state. -/
theorem ae_nonneg_lindleyKernel (m : Measure α) (x : α) :
    ∀ᵐ y ∂m.lindleyKernel x, 0 ≤ y := by
  rw [lindleyKernel_def]
  by_cases h : Measurable fun p : α × α ↦ max (p.1 + p.2) 0
  · rw [Kernel.map_apply _ h, ae_map_iff h.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun _ ↦ le_sup_right
  · simp [Kernel.map_of_not_measurable _ h]

end MeasureTheory.Measure

/-- An invariant measure for the Lindley transition is carried by the nonnegative cone. -/
theorem ProbabilityTheory.Kernel.Invariant.ae_nonneg_lindleyKernel
    {α : Type*} [MeasurableSpace α] [Add α] [Zero α] [SemilatticeSup α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [ClosedIciTopology α]
    {m ν : Measure α} (hν : m.lindleyKernel.Invariant ν) : ∀ᵐ x ∂ν, 0 ≤ x := by
  rw [← hν.def]
  exact Measure.ae_comp_of_ae_ae measurableSet_Ici (ae_of_all _ m.ae_nonneg_lindleyKernel)
