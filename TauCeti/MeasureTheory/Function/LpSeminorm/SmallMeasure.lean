/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The `Lᵖ` seminorm on sets of small measure

For a finite exponent `p`, a function `f ∈ Lᵖ(μ)` has small `Lᵖ` seminorm on every set of small
measure: for every `η > 0` there is `δ > 0` with `‖f‖_{Lᵖ(μ|_s)} < η` whenever `μ s < δ`
(`MeasureTheory.MemLp.exists_pos_eLpNorm_restrict_lt_of_measure_lt`). This is the absolute
continuity of the integral `∫⁻ ‖f‖ₑ ^ p` (`MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt`),
read through the identification of the `Lᵖ` seminorm with the `p`-th root of that integral.

Mathlib's `MeasureTheory.MemLp.eLpNorm_indicator_le` states the same smallness for functions with
values in a normed group and exponents `1 ≤ p`. The version here holds for every finite exponent
and for functions with values in any space with a continuous extended norm, such as `[0, ∞]`. This
is the form needed for mixed norms `‖t ↦ ‖u(t)‖_{L^r}‖_{L^q}`, whose inner norms are extended
reals: in a mixed Lebesgue space with finite outer exponent, the mixed norm over a short time
interval is small.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MemLp

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε]
  [ContinuousENorm ε]

/-- **Absolute continuity of the `Lᵖ` seminorm.** For a finite exponent `p`, a function
`f ∈ Lᵖ(μ)` has `Lᵖ` seminorm less than any given `η > 0` on every set of sufficiently small
measure. -/
theorem exists_pos_eLpNorm_restrict_lt_of_measure_lt {f : α → ε} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp : p ≠ ∞) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ > 0, ∀ s, μ s < δ → eLpNorm f p (μ.restrict s) < η := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨1, one_pos, fun s _ ↦ by
      rw [eLpNorm_exponent_zero hf.aestronglyMeasurable.restrict]
      exact pos_iff_ne_zero.2 hη⟩
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hf.eLpNorm_lt_top
  obtain ⟨δ, hδ, hs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hlt.ne
    (ε := η ^ p.toReal) (by simp [ENNReal.rpow_eq_zero_iff, hη, hpr])
  refine ⟨δ, hδ, fun s hμs ↦ ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable.restrict]
  calc (∫⁻ x in s, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      < (η ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_lt_rpow (hs s hμs) (by positivity)
    _ = η := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

end MeasureTheory.MemLp
