/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivative and constancy of inverse products

The family `t ↦ (B₂ t)⁻¹ * A t * B₁ t` has zero derivative when the frames satisfy
`∂Bᵢ = Ωᵢ Bᵢ` and the solution satisfies `∂A = Ω₂ A - A Ω₁`. An inverse product
`F⁻¹ * G` with zero derivative on a preconnected open set is constant there.
These results give uniqueness from the right Maurer–Cartan form and transport for the
Lax equation.
-/

public section

open ContinuousLinearMap
open scoped Ring

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [HasSummableGeomSeries 𝔸]

/-- If the two frames satisfy their Maurer–Cartan equations and `A` satisfies the Lax
equation at `s`, the derivative of the transformed family vanishes at `s`. -/
theorem DifferentiableAt.fderiv_ringInverse_mul_mul_eq_zero {A B₁ B₂ : E → 𝔸}
    {Ω₁ Ω₂ : E → 𝔸} {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hB : DifferentiableAt 𝕜 B₁ s)
    (hB₂ : DifferentiableAt 𝕜 B₂ s) (hB₂u : IsUnit (B₂ s))
    (hdB : ∀ v, fderiv 𝕜 B₁ s v = Ω₁ v * B₁ s)
    (hdB₂ : ∀ v, fderiv 𝕜 B₂ s v = Ω₂ v * B₂ s)
    (hlax : ∀ v, fderiv 𝕜 A s v = Ω₂ v * A s - A s * Ω₁ v) :
    fderiv 𝕜 (fun t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t) s = 0 := by
  have hderiv :=
    ((hB₂.hasFDerivAt.ringInverse hB₂u).fun_mul' hA.hasFDerivAt).fun_mul' hB.hasFDerivAt
  rw [hderiv.fderiv]
  ext v
  simp [Ring.mul_inverse_cancel_left _ _ hB₂u, hdB v, hdB₂ v, hlax v, mul_sub, sub_mul, mul_assoc,
    MulOpposite.smul_eq_mul_unop, mulLeftRight_apply]
  abel
