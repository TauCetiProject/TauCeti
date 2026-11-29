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
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Conditional expectations of indicators against measures on a sub-σ-algebra

Let `m ≤ m0` be a sub-σ-algebra, `μ` a measure on `m0` whose trim `μ.trim hm` is σ-finite, and
`ρ` a measure on `m` with `ρ ≪ μ.trim hm` that has a Lebesgue decomposition with respect to
`μ.trim hm` (for instance, a σ-finite `ρ`). For an `m0`-measurable set `A` of finite `μ`-measure,
the pull-out property of conditional expectation computes the `ρ`-integral of `‖μ[𝟙_A | m]‖`:

`∫⁻ ‖μ[𝟙_A | m]‖ₑ dρ = ∫⁻_A (dρ / d(μ.trim hm)) dμ`,

where both sides may be infinite. If `ρ` is finite, `μ[𝟙_A | m]` is `ρ`-integrable for every
set `A`.

## Main declarations

* `MeasureTheory.Measure.AbsolutelyContinuous.lintegral_eNorm_condExp_indicator`: the
  `ρ`-integral of `‖μ[𝟙_A | m]‖ₑ` is `∫⁻_A (dρ / d(μ.trim hm)) dμ`, for σ-finite `μ.trim hm`.
* `MeasureTheory.Measure.AbsolutelyContinuous.integrable_condExp_indicator`: `μ[𝟙_A | m]` is
  integrable against a finite `ρ`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure.AbsolutelyContinuous

variable {S : Type*} {m m0 : MeasurableSpace S} {μ : Measure[m0] S} {hm : m ≤ m0}
  {ρ : Measure[m] S}

/-- If `μ.trim hm` is σ-finite and `ρ ≪ μ.trim hm` is a measure on `m` with a Lebesgue
decomposition with respect to `μ.trim hm`, then for an `m0`-measurable set `A` of finite
`μ`-measure, `∫⁻ ‖μ[𝟙_A | m]‖ₑ dρ = ∫⁻_A (dρ / d(μ.trim hm)) dμ`. -/
theorem lintegral_eNorm_condExp_indicator [SigmaFinite (μ.trim hm)]
    [ρ.HaveLebesgueDecomposition (μ.trim hm)] (hac : ρ ≪ μ.trim hm) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    ∫⁻ x, ‖μ[A.indicator (1 : S → ℝ) | m] x‖ₑ ∂ρ = ∫⁻ x in A, ρ.rnDeriv (μ.trim hm) x ∂μ := by
  set h := ρ.rnDeriv (μ.trim hm)
  set g := μ[A.indicator (1 : S → ℝ) | m]
  have hhm : Measurable[m] h := measurable_rnDeriv _ _
  have hgm : Measurable[m] fun x => ‖g x‖ₑ :=
    measurable_eNorm.comp stronglyMeasurable_condExp.measurable
  -- The norm of the conditional expectation of `𝟙_A` is the Lebesgue conditional expectation
  -- of `‖𝟙_A‖ₑ`.
  have hnorm : μ⁻[fun x => ‖A.indicator (1 : S → ℝ) x‖ₑ | m] =ᵐ[μ] fun x => ‖g x‖ₑ :=
    condLExp_eNorm (μ := μ) m ((integrable_indicator_iff hA).2 (integrableOn_const hμA))
      (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
  calc ∫⁻ x, ‖g x‖ₑ ∂ρ
      = ∫⁻ x, h x * ‖g x‖ₑ ∂μ.trim hm := (lintegral_rnDeriv_mul hac hgm.aemeasurable).symm
    _ = ∫⁻ x, h x * ‖g x‖ₑ ∂μ := lintegral_trim hm (hhm.mul hgm)
    _ = ∫⁻ x, h x * μ⁻[fun x => ‖A.indicator (1 : S → ℝ) x‖ₑ | m] x ∂μ :=
      lintegral_congr_ae (hnorm.mono fun x hx => by simp only [hx])
    -- Pull the `m`-measurable weight `h` out of the Lebesgue conditional expectation.
    _ = ∫⁻ x, h x * ‖A.indicator (1 : S → ℝ) x‖ₑ ∂μ :=
      TauCeti.MeasureTheory.lintegral_mul_condLExp hm
        (measurable_const.indicator hA).eNorm.aemeasurable hhm
    _ = ∫⁻ x in A, h x ∂μ := by
      rw [← lintegral_indicator hA]
      congr 1 with x
      by_cases hx : x ∈ A <;> simp [hx]

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm`, the conditional expectation
`μ[𝟙_A | m]` of the indicator of any set `A` is `ρ`-integrable. -/
theorem integrable_condExp_indicator [IsFiniteMeasure ρ] (hac : ρ ≪ μ.trim hm) (A : Set S) :
    Integrable (μ[A.indicator (1 : S → ℝ) | m]) ρ :=
  hac.integrable_condExp_of_ae_norm_le (R := 1) (ae_of_all _ fun x => by
    by_cases hx : x ∈ A <;> simp [hx])

end MeasureTheory.Measure.AbsolutelyContinuous
