/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Tempered

/-!
# Riesz potentials of finite measures

The Riesz potential of a finite measure is finite at Haar-almost every point for positive
orders up to the dimension. Finite measures are tempered
(`TauCeti.IsRieszTempered.of_isFiniteMeasure`), so this is a case of the tail condition
`TauCeti.IsRieszTempered.ae_rieszPotential_lt_top`.
-/

public section

open Module
open scoped ENNReal

namespace MeasureTheory.Measure

open TauCeti

/-- The Riesz potential of a finite measure of positive order at most the dimension is finite
at Haar-almost every point. It is the potential of the constant function `1` for that measure. -/
theorem ae_rieszPotential_const_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν μ : Measure E) [ν.IsAddHaarMeasure] [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 < α) (hαd : α ≤ finrank ℝ E) :
    ∀ᵐ p ∂ν, rieszPotential μ α (fun _ ↦ (1 : ℝ)) p < ∞ :=
  (TauCeti.IsRieszTempered.of_isFiniteMeasure hαd μ).ae_rieszPotential_lt_top hα hαd

end MeasureTheory.Measure
