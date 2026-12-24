/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Real integrals of Radon–Nikodym derivatives

The mass of a finite measure splits into an integral and the mass of its singular part.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)

/-- Truncating the real derivative at a natural level gives an integrable function
under a finite reference measure. -/
theorem integrable_min_toReal_rnDeriv [IsFiniteMeasure P] (k : ℕ) :
    Integrable (fun ω ↦ min (Q.rnDeriv P ω).toReal k) P :=
  .of_bound ((measurable_rnDeriv Q P).ennreal_toReal.min measurable_const).aestronglyMeasurable k
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg k.cast_nonneg)]
      exact min_le_right _ _)

variable [SigmaFinite P]

/-- The mass of a set under `Q` splits into the integral of `dQ / dP` and the singular part. -/
theorem measureReal_eq_setIntegral_rnDeriv_add_singularPart [IsFiniteMeasure Q] (A : Set Ω) :
    Q.real A = ∫ ω in A, (Q.rnDeriv P ω).toReal ∂P + (Q.singularPart P).real A := by
  rw [setIntegral_toReal_rnDeriv_eq_withDensity, add_comm, ← measureReal_add_apply,
    ← haveLebesgueDecomposition_add]

/-- The integral of the derivative and the mass of the singular part add up to one. -/
theorem integral_rnDeriv_add_singularPart [IsProbabilityMeasure Q] :
    ∫ ω, (Q.rnDeriv P ω).toReal ∂P + (Q.singularPart P).real univ = 1 := by
  rw [← setIntegral_univ, ← measureReal_eq_setIntegral_rnDeriv_add_singularPart P Q univ,
    probReal_univ]

end MeasureTheory.Measure
