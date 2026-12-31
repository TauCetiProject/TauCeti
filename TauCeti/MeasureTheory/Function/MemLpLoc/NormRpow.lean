/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MemLpLoc
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Powers of the norm are locally `Lᵖ`

On a finite-dimensional real normed space `E` with an additive Haar measure, the function
`x ↦ ‖x‖ ^ s` is locally `Lᵖ`, for a finite nonzero exponent `p`, when `-dim E < s * p`
(`TauCeti.memLpLoc_norm_rpow`). For `p = 1` this is
`TauCeti.locallyIntegrable_norm_sub_rpow`.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The function `x ↦ ‖x‖ ^ s` is locally `Lᵖ` when `-dim E < s * p`, for `p ≠ 0, ∞`. -/
theorem memLpLoc_norm_rpow {s : ℝ} {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hs : -(finrank ℝ E : ℝ) < s * p.toReal) (U : Set E) :
    MemLpLoc p U (fun x : E ↦ ‖x‖ ^ s) μ := by
  have hmeas : Measurable fun x : E ↦ ‖x‖ ^ s := measurable_norm.pow_const _
  refine memLpLoc_iff.2 fun K _ hK ↦
    (integrable_norm_rpow_iff hmeas.aestronglyMeasurable hp₀ hp).1 ?_
  refine ((locallyIntegrable_norm_sub_rpow (mu := μ) hs (0 : E)).integrableOn_isCompact hK).congr
    (.of_forall fun x ↦ ?_)
  simp only [zero_sub, norm_neg]
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg x)]

end TauCeti
