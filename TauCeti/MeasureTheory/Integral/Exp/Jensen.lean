/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Jensen's inequality for the exponential against a weight

Let `g ≥ 0` be a weight of total mass `M = ∫ g` and `f` a function with `f g`
integrable. Jensen's inequality for the convex function `exp` and the probability measure
`M⁻¹ g μ` reads `exp (M⁻¹ ∫ f g) ≤ M⁻¹ ∫ exp (f) g`, that is

`M exp ((∫ f g) / M) ≤ ∫ exp (f) g`
(`MeasureTheory.mul_exp_integral_mul_div_le_integral_exp_mul`).

Written with the weight `g` rather than the measure `g μ`, the inequality is the form in which it
is applied to potentials `∫ G(w, ·) g(w) dw` of a nonnegative density: it bounds the exponential
of the potential by the potential of the exponential of the kernel. The lower Lebesgue integral
form `MeasureTheory.ofReal_mul_exp_integral_mul_div_le_lintegral` needs no integrability of
`exp (f) g`, since the right side is `∞` without it. For a weight that is not integrable both
statements hold trivially, as the mass `∫ g` is then `0` by convention.

Both sides are compared through the tangent line of `exp` at `y₀ = (∫ f g) / M`,
`exp y₀ (1 + y - y₀) ≤ exp y`, integrated against `g`; for `M = 0` the left side is `0`.
-/

public section

open Filter Real

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g : α → ℝ}

/-- **Jensen's inequality for the exponential against a weight.** For a weight `g ≥ 0` of mass
`M = ∫ g` and `f` with `f g` and `exp (f) g` integrable, `M exp ((∫ f g) / M) ≤ ∫ exp (f) g`. -/
theorem mul_exp_integral_mul_div_le_integral_exp_mul (hg : 0 ≤ᵐ[μ] g)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hefg : Integrable (fun x ↦ exp (f x) * g x) μ) :
    (∫ x, g x ∂μ) * exp ((∫ x, f x * g x ∂μ) / ∫ x, g x ∂μ) ≤ ∫ x, exp (f x) * g x ∂μ := by
  set M := ∫ x, g x ∂μ
  set y₀ := (∫ x, f x * g x ∂μ) / M
  rcases eq_or_ne M 0 with hM | hM
  · rw [hM, zero_mul]
    exact integral_nonneg_of_ae (hg.mono fun x hx ↦ mul_nonneg (exp_pos _).le hx)
  have hgi : Integrable g μ := Integrable.of_integral_ne_zero hM
  -- The tangent line of `exp` at `y₀`, integrated against `g`.
  have htan : ∀ᵐ x ∂μ, exp y₀ * (g x + (f x * g x - y₀ * g x)) ≤ exp (f x) * g x := by
    filter_upwards [hg] with x hx
    have h := add_one_le_exp (f x - y₀)
    rw [exp_sub, le_div_iff₀ (exp_pos _)] at h
    have := mul_le_mul_of_nonneg_right h hx
    linarith
  have hsub : Integrable (fun x ↦ f x * g x - y₀ * g x) μ := hfg.sub (hgi.const_mul y₀)
  have hint : Integrable (fun x ↦ exp y₀ * (g x + (f x * g x - y₀ * g x))) μ :=
    (hgi.add hsub).const_mul _
  calc M * exp y₀ = ∫ x, exp y₀ * (g x + (f x * g x - y₀ * g x)) ∂μ := by
        rw [integral_const_mul, integral_add hgi hsub, integral_sub hfg (hgi.const_mul y₀),
          integral_const_mul, show y₀ * M = ∫ x, f x * g x ∂μ from div_mul_cancel₀ _ hM]
        ring
    _ ≤ ∫ x, exp (f x) * g x ∂μ := integral_mono_ae hint hefg htan

/-- **Jensen's inequality for the exponential against a weight, lower Lebesgue integral form.**
For a weight `g ≥ 0` of mass `M = ∫ g` and `f` with `f g` integrable,
`M exp ((∫ f g) / M) ≤ ∫⁻ exp (f) g`. -/
theorem ofReal_mul_exp_integral_mul_div_le_lintegral (hg : 0 ≤ᵐ[μ] g)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ENNReal.ofReal ((∫ x, g x ∂μ) * exp ((∫ x, f x * g x ∂μ) / ∫ x, g x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (exp (f x) * g x) ∂μ := by
  by_cases hgi : Integrable g μ
  swap
  · simp [integral_undef hgi]
  -- Where `g x ≠ 0`, `f x = (f x g x) / g x`, so `exp (f) g` is measurable.
  have hefg : AEStronglyMeasurable (fun x ↦ exp (f x) * g x) μ := by
    refine ((hfg.aemeasurable.div hgi.aemeasurable).exp.mul hgi.aemeasurable).aestronglyMeasurable
      |>.congr (Eventually.of_forall fun x ↦ ?_)
    rcases eq_or_ne (g x) 0 with h | h
    · simp [h]
    · simp [mul_div_cancel_right₀ _ h]
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ exp (f x) * g x :=
    hg.mono fun x hx ↦ mul_nonneg (exp_pos _).le hx
  by_cases hi : Integrable (fun x ↦ exp (f x) * g x) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg]
    exact ENNReal.ofReal_le_ofReal (mul_exp_integral_mul_div_le_integral_exp_mul hg hfg hi)
  · rw [not_ne_iff.1 fun h ↦ hi ((lintegral_ofReal_ne_top_iff_integrable hefg hnonneg).1 h)]
    exact le_top

end MeasureTheory
