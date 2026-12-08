/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Normalized restriction to a point

Mathlib's `MeasureTheory.Measure.restrict_singleton` writes the restriction of a measure to a
point `x` as `μ {x} • Measure.dirac x`. When the mass `μ {x}` is finite and nonzero, normalizing
that restriction therefore gives the Dirac mass at `x`
(`MeasureTheory.Measure.inv_smul_restrict_singleton`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- The restriction of a measure to a point of finite, nonzero mass, normalized to total mass
one, is the Dirac mass at that point. -/
theorem inv_smul_restrict_singleton {α : Type*} [MeasurableSpace α] (μ : Measure α) {x : α}
    (h0 : μ {x} ≠ 0) (hT : μ {x} ≠ ∞) : (μ {x})⁻¹ • μ.restrict {x} = dirac x := by
  rw [restrict_singleton, smul_smul, ENNReal.inv_mul_cancel h0 hT, one_smul]

end MeasureTheory.Measure
