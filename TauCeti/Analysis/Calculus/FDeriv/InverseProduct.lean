/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Derivative and constancy of inverse products

The family `t ↦ (B₂ t)⁻¹ * A t * B₁ t` has zero derivative when the frames satisfy
`∂Bᵢ = Ωᵢ Bᵢ` and the solution satisfies `∂A = Ω₂ A - A Ω₁`. An inverse product
`F⁻¹ * G` with zero derivative on a preconnected open set is constant there.
These results give uniqueness from the right Maurer–Cartan form and transport for the
Lax equation.
-/

public section

open ContinuousLinearMap Filter Asymptotics
open scoped Ring Topology

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- Recover differentiability of a factor by cancelling the other factor at the base point.
Only its value at the base point must be invertible. -/
theorem DifferentiableAt.of_mul_right_isUnit {A B : E → 𝔸} {s : E}
    (h : DifferentiableAt 𝕜 (fun t ↦ A t * B t) s) (hB : DifferentiableAt 𝕜 B s)
    (hu : IsUnit (B s)) : DifferentiableAt 𝕜 A s := by
  let G := fun t ↦ (A t * B t - A s * B t) * (B s)⁻¹ʳ
  have hg : DifferentiableAt 𝕜 G s :=
    (h.sub (hB.const_mul (A s))).mul_const _
  have hzero : G s = 0 := by simp [G]
  have hG (t : E) : G t = (A t - A s) * (B t * (B s)⁻¹ʳ) := by
    simp only [G, sub_mul, mul_assoc]
  -- The second factor in `G t` tends to one, so `G` is asymptotically equivalent to `A - A s`.
  have he : G ~[𝓝 s] (fun t ↦ A t - A s) := by
    have ht : Tendsto (fun t ↦ B t * (B s)⁻¹ʳ - 1) (𝓝 s) (𝓝 0) := by
      simpa only [Ring.mul_inverse_cancel _ hu, sub_self] using
        (hB.continuousAt.tendsto.mul_const (B s)⁻¹ʳ).sub_const 1
    have ho := (isBigO_refl (fun t ↦ A t - A s) (𝓝 s)).norm_right.mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr ht)
    apply IsLittleO.of_norm_right
    simpa only [Pi.sub_def, hG, mul_sub, mul_one] using ho
  have hgo := hg.isBigO_sub
  simp only [hzero, sub_zero] at hgo
  refine ⟨fderiv 𝕜 G s, hasFDerivAt_iff_isLittleO.mpr ?_⟩
  have hder := hg.hasFDerivAt.isLittleO
  simp only [hzero, sub_zero] at hder
  simpa only [Pi.sub_def, sub_add_sub_cancel] using
    (he.symm.isLittleO.trans_isBigO hgo).add hder

variable [HasSummableGeomSeries 𝔸]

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

/-- Under the Maurer–Cartan and Lax equations on a preconnected open set where `B₂` is
unit-valued, the family `t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t` is constant. -/
theorem IsOpen.ringInverse_mul_mul_eq_of_fderiv_eq [IsRCLikeNormedField 𝕜]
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
  have hz (x : E) (hx : x ∈ U) :
      fderiv 𝕜 (fun t ↦ (B₂ t)⁻¹ʳ * (A * B₁) t) x = 0 := by
    simpa only [Pi.mul_apply, mul_assoc] using
      (hA.differentiableAt (hU.mem_nhds hx)).fderiv_ringInverse_mul_mul_eq_zero
        (hB.differentiableAt (hU.mem_nhds hx)) (hB₂.differentiableAt (hU.mem_nhds hx))
        (hB₂u x hx) (hdB x hx) (hdB₂ x hx) (hlax x hx)
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  simpa only [Pi.mul_apply, mul_assoc] using
    hU.is_const_of_fderiv_eq_zero hUc ((hB₂.inverse hB₂u).mul (hA.mul hB)) hz hs ht
