/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Strict positivity and boundedness of conditional expectations

For a nonnegative integrable real random variable, its conditional expectation is
strictly positive almost everywhere on the event where the variable is strictly positive.
This applies to terminal densities, including conditioning at a bounded stopping time.

The conditional expectation `μ[f | m]` of an essentially bounded function is integrable against
every finite measure `ρ` on `m` with `ρ ≪ μ.trim hm`
(`MeasureTheory.Measure.AbsolutelyContinuous.integrable_condExp_of_ae_norm_le`); in particular so
is the conditional expectation of the indicator of any set
(`MeasureTheory.Measure.AbsolutelyContinuous.integrable_condExp_indicator`). These statements use
Mathlib's convention that `μ[f | m]` is `0` when `f` is not `μ`-integrable or `μ.trim hm` is not
σ-finite, and then they hold trivially.
-/

public section

open Filter Set

namespace MeasureTheory

/-- The conditional expectation of a nonnegative integrable real random variable
is strictly positive almost everywhere on the event where the variable is strictly positive. -/
theorem Integrable.ae_pos_imp_condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf₀ : 0 ≤ᵐ[μ] f) : ∀ᵐ ω ∂μ, 0 < f ω → 0 < μ[f | m] ω := by
  let A := {ω | μ[f | m] ω = 0}
  have hA : MeasurableSet[m] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hint : ∫ ω in A, f ω ∂μ = 0 := by
    rw [← setIntegral_condExp hm hf hA]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hω
  have hz : f =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf₀) hf.integrableOn).mp hint
  filter_upwards [ae_imp_of_ae_restrict hz, condExp_nonneg (m := m) hf₀] with ω hzero hnonneg hpos
  exact lt_of_le_of_ne hnonneg fun heq ↦ hpos.ne' (hzero heq.symm)

/-- The conditional expectation of an integrable strictly positive real random variable
is strictly positive almost everywhere. -/
theorem Integrable.condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hpos : ∀ᵐ ω ∂μ, 0 < f ω) : ∀ᵐ ω ∂μ, 0 < μ[f | m] ω :=
  hpos.mp (hf.ae_pos_imp_condExp_pos hm (hpos.mono fun _ h ↦ h.le))

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm`, the conditional expectation
`μ[f | m]` of a function bounded `μ`-almost everywhere is `ρ`-integrable. This uses Mathlib's
convention that `μ[f | m]` is `0` when `f` is not `μ`-integrable or `μ.trim hm` is not σ-finite;
the statement is then trivial. -/
theorem Measure.AbsolutelyContinuous.integrable_condExp_of_ae_norm_le {S E : Type*}
    {m m0 : MeasurableSpace S} {μ : Measure[m0] S} {hm : m ≤ m0} {ρ : Measure[m] S}
    [IsFiniteMeasure ρ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hac : ρ ≪ μ.trim hm) {f : S → E} {R : ℝ} (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ R) :
    Integrable (μ[f | m]) ρ := by
  have hg : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have hR : (fun x => ‖μ[f | m] x‖) ≤ᵐ[μ.trim hm] fun _ => R :=
    StronglyMeasurable.ae_le_trim_of_stronglyMeasurable hm hg.norm stronglyMeasurable_const
      (ae_bdd_norm_condExp_of_ae_bdd_norm hf)
  exact Integrable.of_bound hg.aestronglyMeasurable R (hac.ae_le hR)

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm`, the conditional expectation
`μ[𝟙_A | m]` of the indicator of any set `A` is `ρ`-integrable. This uses Mathlib's convention
that `μ[𝟙_A | m]` is `0` when `𝟙_A` is not `μ`-integrable (for instance, when `A` is not
measurable or has infinite measure) or `μ.trim hm` is not σ-finite; the statement is then
trivial. -/
theorem Measure.AbsolutelyContinuous.integrable_condExp_indicator {S : Type*}
    {m m0 : MeasurableSpace S} {μ : Measure[m0] S} {hm : m ≤ m0} {ρ : Measure[m] S}
    [IsFiniteMeasure ρ] (hac : ρ ≪ μ.trim hm) (A : Set S) :
    Integrable (μ[A.indicator (1 : S → ℝ) | m]) ρ :=
  hac.integrable_condExp_of_ae_norm_le (R := 1) (ae_of_all _ fun x => by
    by_cases hx : x ∈ A <;> simp [hx])

end MeasureTheory
