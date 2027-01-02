/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GeneratingFunction
import TauCeti.MeasureTheory.Integral.Bind

/-!
# The generating function of a random sum

Let `X 0, X 1, …` be independent random variables in `ℕ` with law `μ`, and let `N` be a random
variable in `ℕ` with law `ρ`, independent of them. The sum `X 0 + ⋯ + X (N - 1)` has the law
`ρ.bind μ.convolutionPower` (`ProbabilityTheory.iIndepFun.hasLaw_sum_range_bind`). Its generating
function is the composition `g ∘ f` of the generating function `g` of `ρ` with the generating
function `f` of `μ`.

## Main results

* `MeasureTheory.Measure.integral_pow_bind_convolutionPower`: the identity on the closed unit disc
  of `ℝ` or `ℂ`.
* `MeasureTheory.Measure.pgf_bind_convolutionPower`: the real case, for `pgf` on `[-1, 1]`.

## References

* W. Feller, *An introduction to probability theory and its applications*, vol. 1, third edition,
  Wiley, 1968, Chapter XII, §1.
-/

public section

open TauCeti.Probability

namespace MeasureTheory.Measure

/-- **The generating function of a random sum.** On the closed unit disc of `𝕜 = ℝ` or `ℂ`, the
generating function of the sum of `N` independent variables of law `μ`, with `N` independent of them
of law `ρ`, is that of `ρ` at the value of that of `μ`. -/
theorem integral_pow_bind_convolutionPower {𝕜 : Type*} [RCLike 𝕜] (ρ μ : Measure ℕ)
    [IsFiniteMeasure ρ] [IsProbabilityMeasure μ] {w : 𝕜} (hw : ‖w‖ ≤ 1) :
    ∫ k, w ^ k ∂ρ.bind μ.convolutionPower = ∫ n, (∫ k, w ^ k ∂μ) ^ n ∂ρ := by
  have hm : AEMeasurable μ.convolutionPower ρ := (measurable_of_countable _).aemeasurable
  have : IsFiniteMeasure (ρ.bind μ.convolutionPower) :=
    ⟨by simp [bind_apply .univ hm]⟩
  rw [integral_bind hm (integrable_pow_of_norm_le_one aemeasurable_id' hw)]
  simp_rw [integral_pow_convolutionPower]

/-- On `[-1, 1]` the generating function of the sum of `N` independent variables of law `μ`, with
`N` independent of them of law `ρ`, is that of `ρ` at the value of that of `μ`. -/
theorem pgf_bind_convolutionPower (ρ μ : Measure ℕ) [IsFiniteMeasure ρ] [IsProbabilityMeasure μ]
    {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (ρ.bind μ.convolutionPower) s = pgf id ρ (pgf id μ s) := by
  simpa only [pgf_def, id_eq] using
    integral_pow_bind_convolutionPower ρ μ (by rwa [Real.norm_eq_abs] : ‖s‖ ≤ 1)

end MeasureTheory.Measure
