/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Process.Occupation.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bochner integrals against an occupation measure

The integral of a vector-valued function `f` against the occupation measure of a process `X` before
a random time `τ` is the expectation of the sum of `f (X n)` over the times `n < τ`
(`MeasureTheory.Measure.integral_occupationMeasure_eq_integral_tsum`). This is the version for
integrable `f` of `MeasureTheory.Measure.lintegral_occupationMeasure_eq_lintegral_tsum`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω α E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}
  {X : ℕ → Ω → α} {τ : Ω → WithTop ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral of `f` against the occupation measure before `τ` is the expected sum of `f (X n)`
over the times `n < τ`, when `f` is integrable for the occupation measure, every `X n` is almost
everywhere measurable on the event `{n < τ}` and these events are null-measurable. -/
theorem integral_occupationMeasure_eq_integral_tsum
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}))
    (hτ : ∀ n : ℕ, NullMeasurableSet {ω | (n : WithTop ℕ) < τ ω} μ) {f : α → E}
    (hf : Integrable f (μ.occupationMeasure X τ)) :
    ∫ y, f y ∂μ.occupationMeasure X τ =
      ∫ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < τ ω}.indicator (fun ω => f (X n ω)) ω ∂μ := by
  have hfn (n : ℕ) :
      AEStronglyMeasurable f ((μ.restrict {ω | (n : WithTop ℕ) < τ ω}).map (X n)) :=
    hf.1.mono_measure (map_restrict_le_occupationMeasure μ X τ n)
  have hsum : ∑' n : ℕ, ∫⁻ ω, ‖{ω | (n : WithTop ℕ) < τ ω}.indicator (fun ω => f (X n ω)) ω‖ₑ ∂μ ≠
      ∞ := by
    simp_rw [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator₀ (hτ _)]
    rw [← lintegral_occupationMeasure hX hf.1.eNorm]
    exact hf.2.ne
  have hmeas (n : ℕ) : AEStronglyMeasurable
      ({ω | (n : WithTop ℕ) < τ ω}.indicator fun ω => f (X n ω)) μ :=
    (aestronglyMeasurable_indicator_iff₀ (hτ n)).2 ((hfn n).comp_aemeasurable (hX n))
  rw [integral_tsum hmeas hsum]
  rw [occupationMeasure_def] at hf ⊢
  rw [integral_sum_measure hf]
  exact tsum_congr fun n => by rw [integral_indicator₀ (hτ n), integral_map (hX n) (hfn n)]

end MeasureTheory.Measure
