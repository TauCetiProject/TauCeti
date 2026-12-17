/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Applying an operator field to `Lᵖ` functions

An operator field whose orbits obey essential bounds `‖A s x‖ ≤ C ‖x‖`, with a null set depending
on `x`, sends `Lᵖ` functions to `Lᵖ` functions as soon as its orbits are almost everywhere
strongly measurable (`MeasureTheory.MemLp.clm_apply_of_forall`); the field need not be measurable
for the operator norm.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An operator field whose orbits `s ↦ A s x` are almost everywhere strongly measurable and
bounded by `C * ‖x‖` almost everywhere sends `Lᵖ` functions to `Lᵖ` functions. The exceptional
null set of the bound may depend on the vector `x`, and the field need not be measurable for the
operator norm. -/
theorem MemLp.clm_apply_of_forall {p : ℝ≥0∞} {u : S → E} (hu : MemLp u p μ)
    {A : S → E →L[𝕜] F} (hA : ∀ x, AEStronglyMeasurable (fun s ↦ A s x) μ) {C : ℝ}
    (hC : ∀ x, ∀ᵐ s ∂μ, ‖A s x‖ ≤ C * ‖x‖) :
    MemLp (fun s ↦ A s (u s)) p μ :=
  hu.of_le_mul (hu.aestronglyMeasurable.clm_apply_of_forall hA)
    (hu.aestronglyMeasurable.ae_norm_clm_apply_le_of_forall (c := fun _ ↦ C) hC)

end MeasureTheory
