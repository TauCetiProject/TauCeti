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

/-- The inverse product of two differentiable families on a preconnected open set
is constant if its derivative vanishes throughout the set and the first family is unit-valued. -/
theorem IsOpen.ringInverse_mul_eq_of_fderiv_eq_zero [IsRCLikeNormedField 𝕜]
    {F G : E → 𝔸} {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : DifferentiableOn 𝕜 F U) (hG : DifferentiableOn 𝕜 G U)
    (hFu : ∀ t ∈ U, IsUnit (F t))
    (hzero : ∀ t ∈ U, fderiv 𝕜 (fun u ↦ (F u)⁻¹ʳ * G u) t = 0)
    {s t : E} (hs : s ∈ U) (ht : t ∈ U) :
    (F s)⁻¹ʳ * G s = (F t)⁻¹ʳ * G t := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have hdiff : DifferentiableOn 𝕜 (fun u ↦ (F u)⁻¹ʳ * G u) U := fun u hu ↦
    (((hF.differentiableAt (hU.mem_nhds hu)).inverse (hFu u hu)).mul
      (hG.differentiableAt (hU.mem_nhds hu))).differentiableWithinAt
  exact hU.is_const_of_fderiv_eq_zero hUc hdiff hzero hs ht
