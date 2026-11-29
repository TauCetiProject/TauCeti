/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Conditional expectations against measures absolutely continuous on a sub-σ-algebra

Let `m ≤ m0` be a sub-σ-algebra, `μ` a measure on `m0` and `ρ` a finite measure on `m` with
`ρ ≪ μ.trim hm`. The conditional expectation `μ[f | m]` of an essentially bounded function is
`ρ`-integrable. For an `m0`-measurable set `A` of finite `μ`-measure, the pull-out property of
conditional expectation computes the `ρ`-integral of `‖μ[𝟙_A | m]‖`:

`∫ ‖μ[𝟙_A | m]‖ dρ = ∫_A (dρ / d(μ.trim hm)) dμ`.

## Main declarations

* `MeasureTheory.Measure.AbsolutelyContinuous.integrable_condExp_of_ae_norm_le`: the conditional
  expectation of an essentially bounded function is integrable against `ρ`.
* `MeasureTheory.Measure.AbsolutelyContinuous.integral_norm_condExp_indicator`: the `ρ`-integral
  of `‖μ[𝟙_A | m]‖` is `∫_A (dρ / d(μ.trim hm)) dμ`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure.AbsolutelyContinuous

variable {S : Type*} {m m0 : MeasurableSpace S} {μ : Measure[m0] S} {hm : m ≤ m0}
  {ρ : Measure[m] S} [IsFiniteMeasure ρ]

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm`, the conditional expectation
`μ[f | m]` of a function bounded `μ`-almost everywhere is `ρ`-integrable. -/
theorem integrable_condExp_of_ae_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hac : ρ ≪ μ.trim hm) {f : S → E} {R : ℝ} (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ R) :
    Integrable (μ[f | m]) ρ := by
  have hg : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have hR : (fun x => ‖μ[f | m] x‖) ≤ᵐ[μ.trim hm] fun _ => R :=
    StronglyMeasurable.ae_le_trim_of_stronglyMeasurable hm hg.norm stronglyMeasurable_const
      (ae_bdd_norm_condExp_of_ae_bdd_norm hf)
  exact Integrable.of_bound hg.aestronglyMeasurable R (hac.ae_le hR)

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm` and `μ.trim hm` is σ-finite, then for
an `m0`-measurable set `A` of finite `μ`-measure,
`∫ ‖μ[𝟙_A | m]‖ dρ = ∫_A (dρ / d(μ.trim hm)) dμ`. -/
theorem integral_norm_condExp_indicator [SigmaFinite (μ.trim hm)] (hac : ρ ≪ μ.trim hm)
    {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    ∫ x, ‖μ[A.indicator (1 : S → ℝ) | m] x‖ ∂ρ =
      ∫ x in A, (ρ.rnDeriv (μ.trim hm) x).toReal ∂μ := by
  set g := μ[A.indicator (1 : S → ℝ) | m]
  set h := fun x => (ρ.rnDeriv (μ.trim hm) x).toReal
  have hgm : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hhm : StronglyMeasurable[m] h :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  have hhi : Integrable h μ := integrable_of_integrable_trim hm Measure.integrable_toReal_rnDeriv
  -- `0 ≤ g` almost everywhere, since `0 ≤ 𝟙_A`.
  have hg0 : 0 ≤ᵐ[μ] g := condExp_nonneg (ae_of_all _ fun x => indicator_nonneg
    (fun _ _ => zero_le_one (α := ℝ)) x)
  -- Pull the `m`-measurable weight `h` into the conditional expectation.
  have hAh : A.indicator (1 : S → ℝ) * h = A.indicator h := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hi : Integrable (A.indicator (1 : S → ℝ) * h) μ := by
    rw [hAh]
    exact hhi.indicator hA
  have hpull := condExp_mul_of_stronglyMeasurable_right hhm hi
    ((integrable_indicator_iff hA).2 (integrableOn_const hμA))
  have hnorm : (fun x => h x * ‖g x‖) =ᵐ[μ] g * h := by
    filter_upwards [hg0] with x hx
    rw [Real.norm_of_nonneg hx, mul_comm, Pi.mul_apply]
  calc ∫ x, ‖g x‖ ∂ρ
      = ∫ x, h x * ‖g x‖ ∂(μ.trim hm) := (integral_rnDeriv_smul hac).symm
    _ = ∫ x, h x * ‖g x‖ ∂μ := (integral_trim hm (hhm.mul hgm.norm)).symm
    _ = ∫ x, μ[A.indicator (1 : S → ℝ) * h | m] x ∂μ :=
      integral_congr_ae (hnorm.trans hpull.symm)
    _ = ∫ x, (A.indicator (1 : S → ℝ) * h) x ∂μ := integral_condExp hm
    _ = ∫ x in A, h x ∂μ := by rw [hAh, integral_indicator hA]

end MeasureTheory.Measure.AbsolutelyContinuous
