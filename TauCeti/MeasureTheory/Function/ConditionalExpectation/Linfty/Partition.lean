/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition
public import TauCeti.MeasureTheory.MeasurableSpace.Discrete
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The conditional expectation on `L∞` for a finite partition

On a finite discrete space with counting measure, the σ-algebra pulled back along a map
`q : α → β` is the σ-algebra of the partition of `α` into the fibres of `q`. The conditional
expectation on `L∞` with respect to it averages over each fibre; the formula is derived from
`TauCeti.condExp_comap_count` for Mathlib's `condExp`.

## Main declarations

* `TauCeti.condExpLinftyCLM_comap_count_ae_eq_fiberAverage`: the formula
  `E[g | q] = fiberAverage q g` for the conditional expectation on `L∞`.
* `TauCeti.condExpLinftyCLM_comap_count_toLp`: the formula above for the `L∞` class
  `MemLp.of_discrete.toLp f` of a function `f`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Partition

open Function

variable {α β : Type*} [Fintype α] [DecidableEq β] (q : α → β)
  [MeasurableSpace α] [DiscreteMeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]

/-- On a finite discrete space with counting measure, the conditional expectation on `L∞` with
respect to the σ-algebra pulled back along `q` averages over each fibre. -/
theorem condExpLinftyCLM_comap_count_ae_eq_fiberAverage
    (g : Lp F ∞ (Measure.count : Measure α)) :
    (condExpLinftyCLM 𝕜 F (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count g : α → F) =ᵐ[Measure.count] fiberAverage q g := by
  rw [← condExp_comap_count q]
  exact condExpLinftyCLM_ae_eq_condExp 𝕜 g Integrable.of_finite

/-- On a finite discrete space with counting measure, the conditional expectation on `L∞` for
the fibres of `q` of the class of `f` is the class of the fibre average of `f`. -/
@[simp]
theorem condExpLinftyCLM_comap_count_toLp (f : α → F) :
    condExpLinftyCLM 𝕜 F (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count (MemLp.of_discrete.toLp f) = MemLp.of_discrete.toLp (fiberAverage q f) := by
  have hf : ⇑(MemLp.of_discrete.toLp f : Lp F ∞ (Measure.count : Measure α)) = f :=
    funext MemLp.of_discrete.toLp_count_apply
  refine Lp.ext ((condExpLinftyCLM_comap_count_ae_eq_fiberAverage q 𝕜 _).trans
    (Measure.ae_count_iff.2 fun x ↦ ?_))
  rw [hf, MemLp.toLp_count_apply]

end Partition

end TauCeti
