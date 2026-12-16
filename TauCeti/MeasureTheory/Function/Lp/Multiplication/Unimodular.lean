/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic

/-!
# Multiplication by a unimodular function on `Lᵖ`

Multiplication by an a.e. strongly measurable scalar function `u` with `‖u x‖ = 1` almost everywhere
preserves the `Lᵖ` norm, and multiplication by `u⁻¹` inverts it. This file bundles it as a linear
isometry equivalence of `Lᵖ(μ; E)`, for `1 ≤ p ≤ ∞`. On `L²(μ; E)` it is a unitary operator.

## Main definitions and results

* `MeasureTheory.Lp.mulUnimodularₗᵢ u hu h1`: multiplication by `u`, as an equivalence
  `Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ`.
* `MeasureTheory.Lp.coeFn_mulUnimodularₗᵢ`, `MeasureTheory.Lp.coeFn_mulUnimodularₗᵢ_symm`: it is
  represented by `x ↦ u x • f x`, and its inverse by `x ↦ (u x)⁻¹ • f x`.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {X 𝕜 E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A function that is unimodular almost everywhere is essentially bounded. -/
private theorem memLp_top_of_ae_norm_eq_one {u : X → 𝕜} (hu : AEStronglyMeasurable u μ)
    (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) : MemLp u ∞ μ :=
  memLp_top_of_bound hu 1 (h1.mono fun _ hx ↦ hx.le)

/-- The inverse of a function that is unimodular almost everywhere is essentially bounded. -/
private theorem memLp_top_inv_of_ae_norm_eq_one {u : X → 𝕜} (hu : AEStronglyMeasurable u μ)
    (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) : MemLp u⁻¹ ∞ μ :=
  memLp_top_of_ae_norm_eq_one hu.inv₀ (h1.mono fun x hx ↦ by simp [hx])

private theorem ae_ne_zero_of_ae_norm_eq_one {u : X → 𝕜} (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    ∀ᵐ x ∂μ, u x ≠ 0 :=
  h1.mono fun x hx ↦ norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)

/-- Multiplication by `v` and then by `u` is the identity when `u v = 1` almost everywhere. -/
private theorem multiplicationOperator_toLp_apply_toLp {u v : X → 𝕜} (hu : MemLp u ∞ μ)
    (hv : MemLp v ∞ μ) (huv : ∀ᵐ x ∂μ, u x * v x = 1) (f : Lp E p μ) :
    multiplicationOperator (hu.toLp u) (multiplicationOperator (hv.toLp v) f) = f := by
  refine Lp.ext ?_
  filter_upwards [multiplicationOperator_ae (hu.toLp u) (multiplicationOperator (hv.toLp v) f),
    multiplicationOperator_ae (hv.toLp v) f, hu.coeFn_toLp, hv.coeFn_toLp, huv]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, smul_smul, h₅, one_smul]

variable (E p) in
/-- **Multiplication by a unimodular function** `u`, as a linear isometry equivalence of
`Lᵖ(μ; E)`. Its inverse is multiplication by `u⁻¹`. -/
def mulUnimodularₗᵢ (u : X → 𝕜) (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (multiplicationOperator ((memLp_top_of_ae_norm_eq_one hu h1).toLp u)).toLinearMap
    (multiplicationOperator ((memLp_top_inv_of_ae_norm_eq_one hu h1).toLp u⁻¹)).toLinearMap
    (LinearMap.ext fun f ↦ multiplicationOperator_toLp_apply_toLp _ _
      ((ae_ne_zero_of_ae_norm_eq_one h1).mono fun _ hx ↦ mul_inv_cancel₀ hx) f)
    (LinearMap.ext fun f ↦ multiplicationOperator_toLp_apply_toLp _ _
      ((ae_ne_zero_of_ae_norm_eq_one h1).mono fun _ hx ↦ inv_mul_cancel₀ hx) f)
  norm_map' := norm_multiplicationOperator_apply_of_ae_norm_eq_one <| by
    filter_upwards [(memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp, h1] with x h₁ h₂
    rw [h₁, h₂]

variable {u : X → 𝕜}

/-- Multiplication by `u` is represented by `x ↦ u x • f x`. -/
theorem coeFn_mulUnimodularₗᵢ (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) : mulUnimodularₗᵢ E p u hu h1 f =ᵐ[μ] fun x ↦ u x • f x := by
  filter_upwards [multiplicationOperator_ae ((memLp_top_of_ae_norm_eq_one hu h1).toLp u) f,
    (memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp] with x h₁ h₂
  rw [← h₂]
  exact h₁

/-- The inverse of multiplication by `u` is represented by `x ↦ (u x)⁻¹ • f x`. -/
theorem coeFn_mulUnimodularₗᵢ_symm (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) : (mulUnimodularₗᵢ E p u hu h1).symm f =ᵐ[μ] fun x ↦ (u x)⁻¹ • f x := by
  filter_upwards [coeFn_mulUnimodularₗᵢ hu h1 ((mulUnimodularₗᵢ E p u hu h1).symm f),
    ae_ne_zero_of_ae_norm_eq_one h1] with x h₁ hx
  rw [LinearIsometryEquiv.apply_symm_apply] at h₁
  rw [h₁, inv_smul_smul₀ hx]

end MeasureTheory.Lp
