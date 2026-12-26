/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Norm.Basic

/-!
# Multiplication by a unimodular function on `Lᵖ`

Multiplication by an a.e. strongly measurable scalar function `u` with `‖u x‖ = 1` almost everywhere
preserves the `Lᵖ` norm, and multiplication by `u⁻¹` inverts it. This file bundles it as a linear
isometry equivalence of `Lᵖ(μ; E)`, for `1 ≤ p ≤ ∞`, over any normed field `𝕜`. When `𝕜` is `RCLike`
and `E` is an inner product space, `L²(μ; E)` is an inner product space and this surjective
isometry is a unitary operator.

## Main definitions and results

* `MeasureTheory.Lp.mulUnimodularₗᵢ E p u hu h1`: multiplication by `u`, as an equivalence
  `Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ`.
* `MeasureTheory.Lp.mulUnimodularₗᵢ_apply`: it is the multiplication operator of the class of `u`
  in `L∞`.
* `MeasureTheory.Lp.mulUnimodularₗᵢ_symm`, `MeasureTheory.Lp.mulUnimodularₗᵢ_symm_apply`: its
  inverse is multiplication by `u⁻¹`, the multiplication operator of the class of `u⁻¹` in `L∞`.
* `MeasureTheory.Lp.coeFn_mulUnimodularₗᵢ`, `MeasureTheory.Lp.coeFn_mulUnimodularₗᵢ_symm`: it is
  represented by `x ↦ u x • f x`, and its inverse by `x ↦ (u x)⁻¹ • f x`.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {X 𝕜 E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The classes in `L∞` of a unimodular `u` and of `u⁻¹` multiply to `1` almost everywhere. -/
private theorem coeFn_toLp_mul_coeFn_toLp_inv {u : X → 𝕜} (hu : AEStronglyMeasurable u μ)
    (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    ⇑((memLp_top_of_ae_norm_eq_one hu h1).toLp u) *
      ⇑((memLp_top_inv_of_ae_norm_eq_one hu h1).toLp u⁻¹) =ᵐ[μ] 1 := by
  filter_upwards [(memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp,
    (memLp_top_inv_of_ae_norm_eq_one hu h1).coeFn_toLp, ae_ne_zero_of_ae_norm_eq_one h1]
    with x h₁ h₂ hx
  simp [h₁, h₂, hx]

variable (E p) in
/-- **Multiplication by a unimodular function** `u`, as a linear isometry equivalence of
`Lᵖ(μ; E)`. Its inverse is multiplication by `u⁻¹`. -/
def mulUnimodularₗᵢ (u : X → 𝕜) (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (multiplicationOperator ((memLp_top_of_ae_norm_eq_one hu h1).toLp u)).toLinearMap
    (multiplicationOperator ((memLp_top_inv_of_ae_norm_eq_one hu h1).toLp u⁻¹)).toLinearMap
    (LinearMap.ext fun f ↦ multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one
      (coeFn_toLp_mul_coeFn_toLp_inv hu h1) f)
    (LinearMap.ext fun f ↦ multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one
      (by rw [mul_comm]; exact coeFn_toLp_mul_coeFn_toLp_inv hu h1) f)
  norm_map' := norm_multiplicationOperator_apply_of_ae_norm_eq_one <| by
    filter_upwards [(memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp, h1] with x h₁ h₂
    rw [h₁, h₂]

variable {u : X → 𝕜}

/-- Multiplication by a unimodular `u` is the multiplication operator of the class of `u` in
`L∞`. -/
theorem mulUnimodularₗᵢ_apply (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) :
    mulUnimodularₗᵢ E p u hu h1 f =
      multiplicationOperator ((memLp_top_of_ae_norm_eq_one hu h1).toLp u) f := by
  unfold mulUnimodularₗᵢ
  rfl

/-- Multiplication by `u` is represented by `x ↦ u x • f x`. -/
theorem coeFn_mulUnimodularₗᵢ (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) : mulUnimodularₗᵢ E p u hu h1 f =ᵐ[μ] fun x ↦ u x • f x := by
  rw [mulUnimodularₗᵢ_apply]
  filter_upwards [multiplicationOperator_ae ((memLp_top_of_ae_norm_eq_one hu h1).toLp u) f,
    (memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂]

/-- The inverse of multiplication by a unimodular `u` is multiplication by `u⁻¹`. -/
@[simp]
theorem mulUnimodularₗᵢ_symm (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    (mulUnimodularₗᵢ E p u hu h1).symm =
      mulUnimodularₗᵢ E p u⁻¹ hu.inv₀ (h1.mono fun x hx ↦ by simp [hx]) := by
  ext1 f
  rw [LinearIsometryEquiv.symm_apply_eq, mulUnimodularₗᵢ_apply, mulUnimodularₗᵢ_apply,
    multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one
      (coeFn_toLp_mul_coeFn_toLp_inv hu h1)]

/-- The inverse of multiplication by a unimodular `u` is the multiplication operator of the class
of `u⁻¹` in `L∞`. -/
theorem mulUnimodularₗᵢ_symm_apply (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) :
    (mulUnimodularₗᵢ E p u hu h1).symm f =
      multiplicationOperator ((memLp_top_inv_of_ae_norm_eq_one hu h1).toLp u⁻¹) f := by
  rw [mulUnimodularₗᵢ_symm, mulUnimodularₗᵢ_apply]

/-- The inverse of multiplication by `u` is represented by `x ↦ (u x)⁻¹ • f x`. -/
theorem coeFn_mulUnimodularₗᵢ_symm (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) : (mulUnimodularₗᵢ E p u hu h1).symm f =ᵐ[μ] fun x ↦ (u x)⁻¹ • f x := by
  rw [mulUnimodularₗᵢ_symm]
  exact coeFn_mulUnimodularₗᵢ _ _ f

end MeasureTheory.Lp
