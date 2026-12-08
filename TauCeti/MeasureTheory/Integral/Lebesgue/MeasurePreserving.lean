/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Weighted Lebesgue integrals transported by measure-preserving maps

Let `f` preserve measure and carry a function `g₀` to `g`, in the sense that `g ∘ f = g₀`
almost everywhere. Then every lower integral against the weight `‖g₀‖ₑ` of a function evaluated
along `f` is the lower integral against `‖g‖ₑ` of the function itself
(`MeasureTheory.MeasurePreserving.lintegral_enorm_mul_comp_eq`). In fluid mechanics this turns an
integral against an initial vorticity in Lagrangian coordinates into an integral against the
transported vorticity in Eulerian coordinates.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

variable {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β] [ENorm G] {μ : Measure α}
  {ν : Measure β} {f : α → β}

/-- If `f` preserves measure and `g ∘ f = g₀` almost everywhere, then
`∫⁻ x, ‖g₀ x‖ₑ * F (f x) ∂μ = ∫⁻ y, ‖g y‖ₑ * F y ∂ν`. -/
theorem lintegral_enorm_mul_comp_eq (hf : MeasurePreserving f μ ν) {g₀ : α → G} {g : β → G}
    (hg : AEMeasurable (fun y ↦ ‖g y‖ₑ) ν) (h : g ∘ f =ᵐ[μ] g₀) {F : β → ℝ≥0∞}
    (hF : AEMeasurable F ν) : ∫⁻ x, ‖g₀ x‖ₑ * F (f x) ∂μ = ∫⁻ y, ‖g y‖ₑ * F y ∂ν := by
  rw [← hf.lintegral_comp' (f := fun y ↦ ‖g y‖ₑ * F y) (hg.mul hF)]
  refine lintegral_congr_ae (h.mono fun x hx ↦ ?_)
  simp only [← hx, Function.comp_apply]

end MeasureTheory.MeasurePreserving
