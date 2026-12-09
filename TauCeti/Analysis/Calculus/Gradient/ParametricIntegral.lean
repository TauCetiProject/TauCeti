/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gradients of parametric integrals

A real integral `x ↦ ∫ F x a ∂μ` depending on a parameter `x` in a real Hilbert space has gradient
`∫ ∇ₓF x₀ a ∂μ` at `x₀` when the gradients of the integrands are dominated by an integrable
function near `x₀`. This is Mathlib's dominated differentiation under the integral sign,
`hasFDerivAt_integral_of_dominated_of_fderiv_le`, read through the Riesz isometry
`InnerProductSpace.toDual`, which commutes with the integral.

## Main statements

* `TauCeti.hasGradientAt_integral_of_dominated_of_gradient_le`.
-/

public section

open MeasureTheory

open scoped Topology Gradient

namespace TauCeti

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace α] {μ : Measure α}

/-- **Differentiation under the integral sign**, gradient form: if the integrands `F x` are
almost everywhere strongly measurable near `x₀`, `F x₀` is integrable, and for almost every `a`
the function `x ↦ F x a` has gradient `F' x a` at every point of a neighbourhood `s` of `x₀`,
with `‖F' x a‖ ≤ bound a` there for an integrable `bound`, then the integral `x ↦ ∫ F x a ∂μ` has
gradient `∫ F' x₀ a ∂μ` at `x₀`. -/
theorem hasGradientAt_integral_of_dominated_of_gradient_le {F : E → α → ℝ} {F' : E → α → E}
    {x₀ : E} {s : Set E} {bound : α → ℝ} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
    (hF'_meas : AEStronglyMeasurable (F' x₀) μ) (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ s, HasGradientAt (F · a) (F' x a) x) :
    HasGradientAt (fun x ↦ ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) x₀ := by
  -- Over `ℝ`, the Riesz map `toDual` used by `HasGradientAt` agrees with `innerSL`, which
  -- commutes with the integral.
  have hdual (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
    ext; simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  have hF'_int : Integrable (F' x₀) μ := bound_integrable.mono' hF'_meas
    (h_bound.mono fun a ha ↦ ha x₀ (mem_of_mem_nhds hs))
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x a ↦ innerSL ℝ (F' x a))
    hs hF_meas hF_int ((innerSL ℝ).continuous.comp_aestronglyMeasurable hF'_meas)
    (h_bound.mono fun a ha x hx ↦ by simpa only [innerSL_apply_norm] using ha x hx)
    bound_integrable (h_diff.mono fun a ha x hx ↦ by
      simpa only [hasGradientAt_iff_hasFDerivAt, hdual] using ha x hx)
  rwa [(innerSL ℝ).integral_comp_comm hF'_int] at h

end TauCeti
