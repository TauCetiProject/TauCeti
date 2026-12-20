/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.MeasureTheory.Measure.RieszCapacity

/-!
# Mutual Riesz energies

For measures `μ` and `ν` on a real normed space, the mutual Riesz energy of order `α` is the
double integral of the bare kernel `‖x - y‖ ^ (α - n)` against `μ` and `ν`.
Taking `μ = ν` recovers the existing Riesz `s`-energy `TauCeti.energy s μ` with `s = n - α`.

## Main declarations

* `TauCeti.rieszMutualEnergy`: the mutual energy of two measures.
* `TauCeti.rieszMutualEnergy_self`: the self-interaction is the corresponding Riesz energy.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The **mutual Riesz energy** of order `α` of measures `μ` and `ν` is the iterated integral
of the bare kernel `‖x - y‖ ^ (α - n)` against `ν` and then `μ`, where `n` is the dimension of
the ambient space. It takes values in `ℝ≥0∞`, so no finiteness hypothesis is needed. -/
noncomputable def rieszMutualEnergy (α : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) ∂ν ∂μ

/-- Unfold `rieszMutualEnergy` into its double integral. -/
theorem rieszMutualEnergy_def (α : ℝ) (μ ν : Measure E) :
    rieszMutualEnergy α μ ν =
      ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) ∂ν ∂μ := (rfl)

/-- The mutual energy of a measure with itself is its Riesz `(n - α)`-energy. -/
@[simp]
theorem rieszMutualEnergy_self (α : ℝ) (μ : Measure E) :
    rieszMutualEnergy α μ μ = energy ((finrank ℝ E : ℝ) - α) μ := by
  rw [rieszMutualEnergy_def, energy_def]
  simp only [eDist_eq_eNorm_sub, neg_sub]

end TauCeti
