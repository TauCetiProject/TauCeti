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

For differentiable families in a normed algebra, the family
`t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t` has zero derivative where `B₂` is locally unit-valued, the frames
satisfy `∂Bᵢ = Ωᵢ Bᵢ`, and the solution satisfies `∂A = Ω₂ A - A Ω₁`. If these equations hold on
a preconnected open set and `B₂` is unit-valued there, the transformed family is constant there
when the scalar field satisfies `IsRCLikeNormedField 𝕜`. These results give uniqueness from the
right Maurer–Cartan form and transport for the Lax equation, including the case of frames
initially equal to one.
-/

public section

open ContinuousLinearMap
open scoped Ring Topology

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- The transformed family has Fréchet derivative zero at `s` when `B₂` is unit-valued near
`s`, the differentiable frames satisfy `∂Bᵢ = Ωᵢ Bᵢ`, and the differentiable family `A` satisfies
the Lax equation there. -/
theorem DifferentiableAt.hasFDerivAt_ringInverse_mul_mul_eq_zero
    {A B₁ B₂ : E → 𝔸}
    {Ω₁ Ω₂ : E → 𝔸} {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hB : DifferentiableAt 𝕜 B₁ s)
    (hB₂ : DifferentiableAt 𝕜 B₂ s)
    (hB₂u : ∀ᶠ t in 𝓝 s, IsUnit (B₂ t))
    (hdB : ∀ v, fderiv 𝕜 B₁ s v = Ω₁ v * B₁ s)
    (hdB₂ : ∀ v, fderiv 𝕜 B₂ s v = Ω₂ v * B₂ s)
    (hlax : ∀ v, fderiv 𝕜 A s v = Ω₂ v * A s - A s * Ω₁ v) :
    HasFDerivAt (fun t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t) (0 : E →L[𝕜] 𝔸) s := by
  have hinv := hB₂.hasFDerivAt.ringInverse_of_eventually_isUnit hB₂u
  refine ((hinv.fun_mul' hA.hasFDerivAt).fun_mul' hB.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [Ring.mul_inverse_cancel_left _ _ hB₂u.self_of_nhds, hdB v, hdB₂ v, hlax v,
    mul_sub, sub_mul, mul_assoc, MulOpposite.smul_eq_mul_unop, mulLeftRight_apply]
  abel

/-- Over a scalar field satisfying `IsRCLikeNormedField 𝕜`, let `A`, `B₁`, and `B₂` be
differentiable on the preconnected open set `U`, with `B₂` unit-valued there. The frame equations
`∂Bᵢ = Ωᵢ Bᵢ` and the Lax equation for `A` make `t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t` constant on `U`. -/
theorem IsOpen.ringInverse_mul_mul_eq_of_frame_and_lax_eqs [IsRCLikeNormedField 𝕜]
    {A B₁ B₂ : E → 𝔸} {Ω₁ Ω₂ : E → E → 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hA : DifferentiableOn 𝕜 A U) (hB : DifferentiableOn 𝕜 B₁ U)
    (hB₂ : DifferentiableOn 𝕜 B₂ U)
    (hB₂u : ∀ t ∈ U, IsUnit (B₂ t))
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₁ t v = Ω₁ t v * B₁ t)
    (hdB₂ : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₂ t v = Ω₂ t v * B₂ t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 A t v = Ω₂ t v * A t - A t * Ω₁ t v)
    {s t : E} (hs : s ∈ U) (ht : t ∈ U) :
    (B₂ s)⁻¹ʳ * A s * B₁ s = (B₂ t)⁻¹ʳ * A t * B₁ t := by
  have hderiv (x : E) (hx : x ∈ U) :
      HasFDerivAt (fun t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t) (0 : E →L[𝕜] 𝔸) x :=
    (hA.differentiableAt (hU.mem_nhds hx)).hasFDerivAt_ringInverse_mul_mul_eq_zero
      (hB.differentiableAt (hU.mem_nhds hx)) (hB₂.differentiableAt (hU.mem_nhds hx))
      (Filter.eventually_of_mem (hU.mem_nhds hx) hB₂u) (hdB x hx) (hdB₂ x hx) (hlax x hx)
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  exact hU.is_const_of_fderiv_eq_zero hUc
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv x hx).fderiv) hs ht

/-- Over a scalar field satisfying `IsRCLikeNormedField 𝕜`, the frame and Lax equations give
transport on a preconnected open set `U` when `A`, `B₁`, and `B₂` are differentiable on `U`,
`B₂ t` is invertible throughout `U`, and `B₁ s` is invertible at the source. -/
theorem IsOpen.mul_mul_ringInverse_eq_of_frame_and_lax_eqs [IsRCLikeNormedField 𝕜]
    {A B₁ B₂ : E → 𝔸} {Ω₁ Ω₂ : E → E → 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hA : DifferentiableOn 𝕜 A U) (hB : DifferentiableOn 𝕜 B₁ U)
    (hB₂ : DifferentiableOn 𝕜 B₂ U)
    (hB₂u : ∀ t ∈ U, IsUnit (B₂ t))
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₁ t v = Ω₁ t v * B₁ t)
    (hdB₂ : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₂ t v = Ω₂ t v * B₂ t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 A t v = Ω₂ t v * A t - A t * Ω₁ t v)
    {s s' : E} (hs : s ∈ U) (hs' : s' ∈ U) (hBu : IsUnit (B₁ s)) :
    A s' * (B₁ s' * (B₁ s)⁻¹ʳ) = (B₂ s' * (B₂ s)⁻¹ʳ) * A s := by
  have hc := hU.ringInverse_mul_mul_eq_of_frame_and_lax_eqs hUc hA hB hB₂ hB₂u hdB hdB₂ hlax hs' hs
  rw [← mul_assoc, eq_comm, Ring.eq_mul_inverse_iff_mul_eq _ _ _ hBu]
  simp only [mul_assoc] at hc ⊢
  rw [← hc, Ring.mul_inverse_cancel_left _ _ (hB₂u s' hs')]
