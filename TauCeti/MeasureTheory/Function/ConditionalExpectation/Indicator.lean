/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Conditional expectations against measures on a sub-σ-algebra

Let `m ≤ m0` be a sub-σ-algebra, `μ` a measure on `m0` whose trim `μ.trim hm` is σ-finite, and
`ρ` a measure on `m` with `ρ ≪ μ.trim hm` that has a Lebesgue decomposition with respect to
`μ.trim hm` (for instance, a σ-finite `ρ`). For a nonnegative `μ`-integrable real function `f`,
the pull-out property of conditional expectation computes the `ρ`-integral of `‖μ[f | m]‖`:

`∫⁻ ‖μ[f | m]‖ₑ dρ = ∫⁻ (dρ / d(μ.trim hm)) ‖f‖ₑ dμ`,

where both sides may be infinite. For the indicator of an `m0`-measurable set `A` of finite
`μ`-measure this reads `∫⁻ ‖μ[𝟙_A | m]‖ₑ dρ = ∫⁻_A (dρ / d(μ.trim hm)) dμ`.

If `ρ` is finite, the conditional expectation `μ[𝟙_A | m]` of the indicator of any set `A` is
`ρ`-integrable. This uses Mathlib's convention that `μ[𝟙_A | m]` is `0` when `𝟙_A` is not
`μ`-integrable or `μ.trim hm` is not σ-finite, and then it holds trivially.

## Main declarations

* `MeasureTheory.Measure.AbsolutelyContinuous.lintegral_eNorm_condExp`: the `ρ`-integral of
  `‖μ[f | m]‖ₑ` is `∫⁻ (dρ / d(μ.trim hm)) ‖f‖ₑ dμ`, for nonnegative integrable `f` and σ-finite
  `μ.trim hm`.
* `MeasureTheory.Measure.AbsolutelyContinuous.lintegral_eNorm_condExp_indicator`: the
  `ρ`-integral of `‖μ[𝟙_A | m]‖ₑ` is `∫⁻_A (dρ / d(μ.trim hm)) dμ`, for σ-finite `μ.trim hm`.
* `MeasureTheory.Measure.AbsolutelyContinuous.integrable_condExp_indicator`: for finite `ρ`,
  `μ[𝟙_A | m]` is `ρ`-integrable.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure.AbsolutelyContinuous

variable {S : Type*} {m m0 : MeasurableSpace S} {μ : Measure[m0] S} {hm : m ≤ m0}
  {ρ : Measure[m] S}

/-- If `μ.trim hm` is σ-finite and `ρ ≪ μ.trim hm` is a measure on `m` with a Lebesgue
decomposition with respect to `μ.trim hm`, then for a nonnegative `μ`-integrable real function
`f`, `∫⁻ ‖μ[f | m]‖ₑ dρ = ∫⁻ (dρ / d(μ.trim hm)) ‖f‖ₑ dμ`. -/
theorem lintegral_eNorm_condExp [SigmaFinite (μ.trim hm)]
    [ρ.HaveLebesgueDecomposition (μ.trim hm)] (hac : ρ ≪ μ.trim hm) {f : S → ℝ}
    (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    ∫⁻ x, ‖μ[f | m] x‖ₑ ∂ρ = ∫⁻ x, ρ.rnDeriv (μ.trim hm) x * ‖f x‖ₑ ∂μ := by
  set h := ρ.rnDeriv (μ.trim hm)
  have hhm : Measurable[m] h := measurable_rnDeriv _ _
  have hgm : Measurable[m] fun x => ‖μ[f | m] x‖ₑ :=
    measurable_eNorm.comp stronglyMeasurable_condExp.measurable
  calc ∫⁻ x, ‖μ[f | m] x‖ₑ ∂ρ
      = ∫⁻ x, h x * ‖μ[f | m] x‖ₑ ∂μ.trim hm :=
        (lintegral_rnDeriv_mul hac hgm.aemeasurable).symm
    _ = ∫⁻ x, h x * ‖μ[f | m] x‖ₑ ∂μ := lintegral_trim hm (hhm.mul hgm)
    -- The norm of the conditional expectation of `f` is the Lebesgue conditional expectation
    -- of `‖f‖ₑ`.
    _ = ∫⁻ x, h x * μ⁻[fun x => ‖f x‖ₑ | m] x ∂μ :=
      lintegral_congr_ae ((condLExp_eNorm m hf hf0).mono fun x hx => by simp only [hx])
    -- Pull the `m`-measurable weight `h` out of the Lebesgue conditional expectation.
    _ = ∫⁻ x, h x * ‖f x‖ₑ ∂μ :=
      TauCeti.MeasureTheory.lintegral_mul_condLExp hm hf.aemeasurable.eNorm hhm

/-- If `μ.trim hm` is σ-finite and `ρ ≪ μ.trim hm` is a measure on `m` with a Lebesgue
decomposition with respect to `μ.trim hm`, then for an `m0`-measurable set `A` of finite
`μ`-measure, `∫⁻ ‖μ[𝟙_A | m]‖ₑ dρ = ∫⁻_A (dρ / d(μ.trim hm)) dμ`. -/
theorem lintegral_eNorm_condExp_indicator [SigmaFinite (μ.trim hm)]
    [ρ.HaveLebesgueDecomposition (μ.trim hm)] (hac : ρ ≪ μ.trim hm) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    ∫⁻ x, ‖μ[A.indicator (1 : S → ℝ) | m] x‖ₑ ∂ρ = ∫⁻ x in A, ρ.rnDeriv (μ.trim hm) x ∂μ := by
  rw [hac.lintegral_eNorm_condExp (f := A.indicator 1)
    ((integrable_indicator_iff hA).2 (integrableOn_const hμA))
    (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x), ← lintegral_indicator hA]
  congr 1 with x
  by_cases hx : x ∈ A <;> simp [hx]

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm`, the conditional expectation
`μ[𝟙_A | m]` of the indicator of any set `A` is `ρ`-integrable. This uses Mathlib's convention
that `μ[𝟙_A | m]` is `0` when `𝟙_A` is not `μ`-integrable (for instance, when `A` has infinite
measure) or `μ.trim hm` is not σ-finite; the statement is then trivial. -/
theorem integrable_condExp_indicator [IsFiniteMeasure ρ] (hac : ρ ≪ μ.trim hm) (A : Set S) :
    Integrable (μ[A.indicator (1 : S → ℝ) | m]) ρ :=
  hac.integrable_condExp_of_ae_norm_le (R := 1) (ae_of_all _ fun x => by
    by_cases hx : x ∈ A <;> simp [hx])

end MeasureTheory.Measure.AbsolutelyContinuous
