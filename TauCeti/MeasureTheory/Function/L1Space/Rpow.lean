/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Integrable functions multiplied by a real power

A real power of a function with values in `[a, b]`, `0 < a`, is bounded, so its product with an
integrable function is integrable (`MeasureTheory.Integrable.rpow_mul`).
-/

public section

open Set

/-- If `v` is integrable and `u` has values in `[a, b]` almost everywhere, with `0 < a`, then
`u ^ r * v` is integrable for every real exponent `r`. -/
theorem MeasureTheory.Integrable.rpow_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} {a b : ℝ} (hv : Integrable v μ) (hu : AEMeasurable u μ) (ha : 0 < a)
    (hab : ∀ᵐ x ∂μ, u x ∈ Icc a b) (r : ℝ) : Integrable (fun x ↦ u x ^ r * v x) μ := by
  refine hv.bdd_mul (c := max (a ^ r) (b ^ r)) (hu.pow_const r).aestronglyMeasurable
    (hab.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha.trans_le hx.1).le _)]
  simpa using Real.rpow_le_max_mul_rpow ha zero_le_one (by simpa using hx.1)
    (by simpa using hx.2) r
