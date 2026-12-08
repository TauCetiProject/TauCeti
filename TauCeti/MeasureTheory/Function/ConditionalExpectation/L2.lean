/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Orthogonality of the conditional expectation in `L²`

For functions with values in a real inner product space, the residual `g - μ[g | m]` of an
integrable `g` is orthogonal to every `m`-measurable `f`: `∫ ⟪f, g - μ[g | m]⟫ = 0`. For square
integrable functions and a finite measure this gives the Pythagorean identity

`∫ ‖f - g‖² = ∫ ‖f - μ[g | m]‖² + ∫ ‖μ[g | m] - g‖²`

for every square integrable `m`-measurable `f`, so `μ[g | m]` is the best `L²` approximation of
`g` by `m`-measurable functions. Mathlib states the projection property for classes in `L²` with
`MeasureTheory.condExpL2`; these are the forms for functions and the pointwise conditional
expectation `μ[g | m]`, which is how least-squares objectives in probability are written.

## Main results

* `TauCeti.MeasureTheory.integral_inner_sub_condExp`: the residual of the conditional expectation
  is orthogonal to every `m`-measurable function.
* `TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp`: the Pythagorean identity for the
  conditional expectation.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace MeasureTheory

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Orthogonality of the conditional-expectation residual.** If `f` is a.e. `m`-measurable and
`g` is integrable, with values in a real inner product space, then the residual `g - μ[g | m]` is
orthogonal to `f`: `∫ ⟪f, g - μ[g | m]⟫ = 0`. No integrability of the inner product is assumed:
without it the integral is `0` by convention. For real-valued functions this is
`TauCeti.MeasureTheory.integral_mul_sub_condExp`. -/
theorem integral_inner_sub_condExp (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {f g : Ω → E}
    (hf : AEStronglyMeasurable[m] f μ) (hg : Integrable g μ) :
    ∫ ω, inner ℝ (f ω) (g ω - μ[g | m] ω) ∂μ = 0 := by
  by_cases hfg : Integrable (fun ω ↦ inner ℝ (f ω) (g ω - μ[g | m] ω)) μ
  swap
  · exact integral_undef hfg
  -- The residual has conditional expectation `0`.
  have hres : μ[g - μ[g | m] | m] =ᵐ[μ] 0 := by
    refine (condExp_sub hg integrable_condExp m).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hf
    (g := g - μ[g | m]) hfg (hg.sub integrable_condExp)
  have hzero : μ[fun ω ↦ inner ℝ (f ω) (g ω - μ[g | m] ω) | m] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hres] with ω h1 h2
    refine h1.trans ?_
    rw [h2, Pi.zero_apply, map_zero, Pi.zero_apply]
  calc ∫ ω, inner ℝ (f ω) (g ω - μ[g | m] ω) ∂μ
      = ∫ ω, μ[fun ω ↦ inner ℝ (f ω) (g ω - μ[g | m] ω) | m] ω ∂μ :=
        (integral_condExp hm).symm
    _ = 0 := by simp [integral_congr_ae hzero]

/-- **Pythagoras for the conditional expectation.** For a finite measure, a square integrable `g`
and a square integrable a.e. `m`-measurable `f`, with values in a real inner product space,
`∫ ‖f - g‖² = ∫ ‖f - μ[g | m]‖² + ∫ ‖μ[g | m] - g‖²`. So `μ[g | m]` minimizes the mean squared
distance to `g` among square integrable `m`-measurable functions. -/
theorem integral_norm_sub_sq_eq_add_condExp [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f g : Ω → E}
    (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ =
      ∫ ω, ‖f ω - μ[g | m] ω‖ ^ 2 ∂μ + ∫ ω, ‖μ[g | m] ω - g ω‖ ^ 2 ∂μ := by
  have hc : MemLp (μ[g | m]) 2 μ := hg.condExp one_le_two
  have ha : MemLp (fun ω ↦ f ω - μ[g | m] ω) 2 μ := hf₂.sub hc
  have hb : MemLp (fun ω ↦ μ[g | m] ω - g ω) 2 μ := hc.sub hg
  have hab : Integrable (fun ω ↦ inner ℝ (f ω - μ[g | m] ω) (μ[g | m] ω - g ω)) μ :=
    memLp_one_iff_integrable.1 <| ha.of_bilin (fun u v ↦ inner ℝ u v) 1 hb continuous_inner
      (.of_forall fun ω ↦ by simpa using nnNorm_inner_le_nnNorm _ _)
  -- The cross term vanishes because `f - μ[g | m]` is `m`-measurable.
  have hcross : ∫ ω, inner ℝ (f ω - μ[g | m] ω) (μ[g | m] ω - g ω) ∂μ = 0 := by
    have h := integral_inner_sub_condExp hm (f := fun ω ↦ f ω - μ[g | m] ω)
      (hf.sub stronglyMeasurable_condExp.aestronglyMeasurable) (hg.integrable one_le_two)
    simp_rw [← neg_sub (g _), inner_neg_right, integral_neg, h, neg_zero]
  have hsplit (ω : Ω) : ‖f ω - g ω‖ ^ 2 = ‖f ω - μ[g | m] ω‖ ^ 2 +
      2 * inner ℝ (f ω - μ[g | m] ω) (μ[g | m] ω - g ω) + ‖μ[g | m] ω - g ω‖ ^ 2 := by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have h₁ := ha.integrable_norm_pow two_ne_zero
  have h₂ := hab.const_mul 2
  have h₁₂ : Integrable (fun ω ↦ ‖f ω - μ[g | m] ω‖ ^ 2 +
      2 * inner ℝ (f ω - μ[g | m] ω) (μ[g | m] ω - g ω)) μ := h₁.add h₂
  simp_rw [hsplit]
  rw [integral_add h₁₂ (hb.integrable_norm_pow two_ne_zero), integral_add h₁ h₂,
    integral_const_mul, hcross, mul_zero, add_zero]

end MeasureTheory

end TauCeti
