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
a preconnected open set and `B₂` is unit-valued there, the transformed family is constant there.
These results give uniqueness from the right Maurer–Cartan form and transport for the
Lax equation, including the case of frames initially equal to one. Inverting a unit-valued
solution exchanges the coefficients in its Lax equation.
-/

public section

open ContinuousLinearMap
open scoped Ring Topology

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

private theorem fderiv_transform_eq_zero {A B₁ B₂ : E → 𝔸}
    {Ω₁ Ω₂ : E → 𝔸} {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hB : DifferentiableAt 𝕜 B₁ s)
    (hinv : HasFDerivAt (fun t ↦ (B₂ t)⁻¹ʳ)
      (-(mulLeftRight 𝕜 𝔸 (B₂ s)⁻¹ʳ (B₂ s)⁻¹ʳ ∘L fderiv 𝕜 B₂ s)) s)
    (hB₂u : IsUnit (B₂ s))
    (hdB : ∀ v, fderiv 𝕜 B₁ s v = Ω₁ v * B₁ s)
    (hdB₂ : ∀ v, fderiv 𝕜 B₂ s v = Ω₂ v * B₂ s)
    (hlax : ∀ v, fderiv 𝕜 A s v = Ω₂ v * A s - A s * Ω₁ v) :
    fderiv 𝕜 (fun t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t) s = 0 := by
  have hderiv :=
    (hinv.fun_mul' hA.hasFDerivAt).fun_mul' hB.hasFDerivAt
  rw [hderiv.fderiv]
  ext v
  simp [Ring.mul_inverse_cancel_left _ _ hB₂u, hdB v, hdB₂ v, hlax v, mul_sub, sub_mul, mul_assoc,
    MulOpposite.smul_eq_mul_unop, mulLeftRight_apply]
  abel

/-- The transformed family has derivative zero at
`s` when `B₂` is unit-valued near `s`, the differentiable frames satisfy their equations,
and the differentiable family `A` satisfies the Lax equation there. -/
theorem DifferentiableAt.fderiv_ringInverse_mul_mul_eq_zero
    {A B₁ B₂ : E → 𝔸}
    {Ω₁ Ω₂ : E → 𝔸} {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hB : DifferentiableAt 𝕜 B₁ s)
    (hB₂ : DifferentiableAt 𝕜 B₂ s)
    (hB₂u : ∀ᶠ t in 𝓝 s, IsUnit (B₂ t))
    (hdB : ∀ v, fderiv 𝕜 B₁ s v = Ω₁ v * B₁ s)
    (hdB₂ : ∀ v, fderiv 𝕜 B₂ s v = Ω₂ v * B₂ s)
    (hlax : ∀ v, fderiv 𝕜 A s v = Ω₂ v * A s - A s * Ω₁ v) :
    fderiv 𝕜 (fun t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t) s = 0 :=
  fderiv_transform_eq_zero hA hB (hB₂.hasFDerivAt.ringInverse_of_eventually_isUnit hB₂u)
    hB₂u.self_of_nhds hdB hdB₂ hlax

/-- Under the Maurer–Cartan and Lax equations on a preconnected open set where `B₂` is
unit-valued, the family `t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t` is constant. -/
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
  have hi (x : E) (hx : x ∈ U) :=
    (hB₂.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.ringInverse_of_eventually_isUnit
      (Filter.eventually_of_mem (hU.mem_nhds hx) hB₂u)
  have hz (x : E) (hx : x ∈ U) :
      fderiv 𝕜 (fun t ↦ (B₂ t)⁻¹ʳ * (A * B₁) t) x = 0 := by
    simpa only [Pi.mul_apply, mul_assoc] using
      fderiv_transform_eq_zero (hA.differentiableAt (hU.mem_nhds hx))
        (hB.differentiableAt (hU.mem_nhds hx)) (hi x hx)
        (hB₂u x hx) (hdB x hx) (hdB₂ x hx) (hlax x hx)
  have hinv : DifferentiableOn 𝕜 (fun x ↦ (B₂ x)⁻¹ʳ) U :=
    fun x hx ↦ (hi x hx).differentiableAt.differentiableWithinAt
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  simpa only [Pi.mul_apply, mul_assoc] using
    hU.is_const_of_fderiv_eq_zero hUc (hinv.mul (hA.mul hB)) hz hs ht

/-- Inverting a unit-valued solution exchanges the two coefficients in the Lax equation. -/
theorem DifferentiableAt.fderiv_ringInverse_eq_mul_sub_mul
    {A : E → 𝔸} {X Y : 𝔸} {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hAu : ∀ᶠ t in 𝓝 s, IsUnit (A t)) (v : E)
    (hlax : fderiv 𝕜 A s v = X * A s - A s * Y) :
    fderiv 𝕜 (fun t ↦ (A t)⁻¹ʳ) s v = Y * (A s)⁻¹ʳ - (A s)⁻¹ʳ * X := by
  have h := congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v)
    (hA.hasFDerivAt.ringInverse_of_eventually_isUnit hAu).fderiv
  rw [h]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, mulLeftRight_apply, hlax, mul_sub,
    sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hAu.self_of_nhds, mul_one]
  rw [Ring.inverse_mul_cancel_left _ _ hAu.self_of_nhds]
  abel

/-- On a preconnected open set where `B₂` is unit-valued, frames satisfying the Maurer–Cartan
equations with identity initial values intertwine the solution of the Lax equation with its
initial value. -/
theorem IsOpen.mul_eq_mul_of_frame_and_lax_eqs [IsRCLikeNormedField 𝕜]
    {A B₁ B₂ : E → 𝔸} {Ω₁ Ω₂ : E → E → 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) {s₀ : E} (hs₀ : s₀ ∈ U)
    (hA : DifferentiableOn 𝕜 A U) (hB : DifferentiableOn 𝕜 B₁ U)
    (hB₂ : DifferentiableOn 𝕜 B₂ U)
    (hB₂u : ∀ t ∈ U, IsUnit (B₂ t))
    (hinit : B₁ s₀ = 1) (hinitσ : B₂ s₀ = 1)
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₁ t v = Ω₁ t v * B₁ t)
    (hdB₂ : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₂ t v = Ω₂ t v * B₂ t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 A t v = Ω₂ t v * A t - A t * Ω₁ t v)
    {s : E} (hs : s ∈ U) :
    A s * B₁ s = B₂ s * A s₀ := by
  have hconst :=
    hU.ringInverse_mul_mul_eq_of_frame_and_lax_eqs hUc hA hB hB₂ hB₂u hdB hdB₂ hlax hs hs₀
  rw [hinitσ, hinit, Ring.inverse_one, one_mul, mul_one] at hconst
  calc A s * B₁ s = B₂ s * ((B₂ s)⁻¹ʳ * A s * B₁ s) := by
        rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ (hB₂u s hs)]
    _ = B₂ s * A s₀ := by rw [hconst]

/-- The frame and Lax equations give transport on a preconnected open set `U` when
`B₂ t` is invertible throughout `U` and `B₁ s` is invertible at the source. -/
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
