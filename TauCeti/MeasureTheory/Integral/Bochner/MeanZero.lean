/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Subtracting a constant against a function of integral zero

If `ψ` is integrable with `∫ ψ = 0`, then a constant `c` can be subtracted from the other factor
of an integral of a product with `ψ` without changing its value: `∫ ψ • (f - c) = ∫ ψ • f`. This
is the cancellation step for kernels, atoms and wavelets of mean zero: with `c` a value or an
average of `f`, it replaces the size of `f` by its oscillation.

No integrability of the product `ψ • f` is assumed. Since `ψ • c` is integrable, the integrands
`ψ • (f - c)` and `ψ • f` are both integrable or both not, and in the second case both integrals
are `0` by convention. The measure is arbitrary, so `μ.restrict s` gives the statements for
integrals over a set `s`. The space in which `ψ` takes its values is assumed complete in the
`•` form and in the form for a continuous linear map; without this the statements can fail.

## Main results

* `MeasureTheory.integral_sub_eq_left_of_integral_eq_zero`: `∫ (f - g) = ∫ f` for every `f`, if `g`
  is integrable with `∫ g = 0`.
* `ContinuousLinearMap.integral_sub_comp_of_integral_eq_zero`: `∫ (f - L ψ) = ∫ f` for every `f` and
  every continuous linear map `L`. It gives the forms below and those for other bilinear pairings.
* `MeasureTheory.Integrable.lintegral_eNorm_integral_le_of_integral_eq_zero`: for s-finite measures,
  `∫ ‖∫ K x y (ψ y) dy‖ dx ≤ ∫ (∫ ‖K x y - L x‖ dx) ‖ψ y‖ dy` for an operator-valued kernel `K`.
* `MeasureTheory.Integrable.lintegral_eNorm_integral_le_mul_of_integral_eq_zero`: the bound
  `B ∫ ‖ψ y‖ dy` if also `∫ ‖K x y - L x‖ dx ≤ B` for almost every `y` with `ψ y ≠ 0`.
  `TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander` is an application.
* `MeasureTheory.integral_smul_sub_const_of_integral_eq_zero`: `∫ ψ • (f - c) = ∫ ψ • f`.
* `MeasureTheory.integral_mul_sub_const_of_integral_eq_zero`: `∫ ψ * (f - c) = ∫ ψ * f`.
* `MeasureTheory.integral_sub_const_mul_of_integral_eq_zero`: `∫ (f - c) * ψ = ∫ f * ψ`.
* `MeasureTheory.integral_mul_eq_setIntegral_sub_const_mul`: if `ψ` is integrable on `B`, vanishes
  almost everywhere off `B`, and has `∫ ψ = 0`, then `∫ φ * ψ = ∫_B (φ - c) * ψ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Subtracting an integrable function `g` with `∫ g = 0` does not change the integral of any
function `f`. Integrability of `f` is not assumed: without it, `f - g` is not integrable either, and
both integrals are `0` by convention. -/
theorem integral_sub_eq_left_of_integral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : α → E) {g : α → E} (hg : Integrable g μ) (h0 : ∫ x, g x ∂μ = 0) :
    ∫ x, (f x - g x) ∂μ = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_sub hf hg, h0, sub_zero]
  · have hfg : ¬Integrable (fun x ↦ f x - g x) μ := fun h ↦
      hf (by simpa only [Pi.add_def, sub_add_cancel] using h.add hg)
    rw [integral_undef hf, integral_undef hfg]

/-- If `ψ` is integrable with `∫ ψ = 0`, then `∫ (f - L ψ) = ∫ f` for every continuous linear map
`L` and every function `f`. Integrability of `f` is not assumed: without it, both integrals are `0`
by convention. For a continuous bilinear map `B`, the case `L = B.flip c` is the cancellation
`∫ B ψ (f - c) = ∫ B ψ f`. -/
theorem _root_.ContinuousLinearMap.integral_sub_comp_of_integral_eq_zero {E F : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : F →L[ℝ] E)
    {ψ : α → F} (hψ : Integrable ψ μ) (h0 : ∫ x, ψ x ∂μ = 0) (f : α → E) :
    ∫ x, (f x - L (ψ x)) ∂μ = ∫ x, f x ∂μ := by
  by_cases hE : CompleteSpace E
  · have h := L.integral_comp_comm hψ
    rw [h0, map_zero] at h
    exact integral_sub_eq_left_of_integral_eq_zero f (L.integrable_comp hψ) h
  · simp only [integral_of_not_completeSpace hE]

/-- If `ψ` is integrable with values in a complete space and `∫ ψ = 0`, then for s-finite measures
and an operator-valued kernel `K` the `L¹` norm of `x ↦ ∫ K x y (ψ y) dy` is at most
`∫ (∫ ‖K x y - L x‖ dx) ‖ψ y‖ dy`, for every `L` such that `K x y - L x` is almost everywhere
strongly measurable in `(x, y)`. -/
theorem Integrable.lintegral_eNorm_integral_le_of_integral_eq_zero {β E F : Type*}
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] [SFinite μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : α → E}
    (hψ : Integrable ψ μ) (h0 : ∫ y, ψ y ∂μ = 0) {K : β → α → E →L[ℝ] F} {L : β → E →L[ℝ] F}
    (hK : AEStronglyMeasurable (fun p ↦ K p.1 p.2 - L p.1) (ν.prod μ)) :
    ∫⁻ x, ‖∫ y, K x y (ψ y) ∂μ‖ₑ ∂ν ≤ ∫⁻ y, (∫⁻ x, ‖K x y - L x‖ₑ ∂ν) * ‖ψ y‖ₑ ∂μ := by
  calc ∫⁻ x, ‖∫ y, K x y (ψ y) ∂μ‖ₑ ∂ν ≤ ∫⁻ x, ∫⁻ y, ‖K x y - L x‖ₑ * ‖ψ y‖ₑ ∂μ ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        rw [← (L x).integral_sub_comp_of_integral_eq_zero hψ h0]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
        simpa only [sub_apply] using (K x y - L x).le_opENorm (ψ y)
    _ = ∫⁻ y, (∫⁻ x, ‖K x y - L x‖ₑ ∂ν) * ‖ψ y‖ₑ ∂μ := by
        rw [lintegral_lintegral_swap (hK.eNorm.mul hψ.1.eNorm.comp_snd)]
        simp only [lintegral_mul_const' _ _ eNorm_ne_top]

/-- If `ψ` is integrable with values in a complete space and `∫ ψ = 0`, then for s-finite measures
and an operator-valued kernel `K` the `L¹` norm of `x ↦ ∫ K x y (ψ y) dy` is at most `B ∫ ‖ψ‖`, as
soon as there is an `L` such that `K x y - L x` is almost everywhere strongly measurable in `(x, y)`
and `∫ ‖K x y - L x‖ dx ≤ B` for almost every `y` with `ψ y ≠ 0`. -/
theorem Integrable.lintegral_eNorm_integral_le_mul_of_integral_eq_zero {β E F : Type*}
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] [SFinite μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : α → E}
    (hψ : Integrable ψ μ) (h0 : ∫ y, ψ y ∂μ = 0) {K : β → α → E →L[ℝ] F} {L : β → E →L[ℝ] F}
    (hK : AEStronglyMeasurable (fun p ↦ K p.1 p.2 - L p.1) (ν.prod μ)) {B : ℝ≥0∞}
    (hB : ∀ᵐ y ∂μ, ψ y ≠ 0 → ∫⁻ x, ‖K x y - L x‖ₑ ∂ν ≤ B) :
    ∫⁻ x, ‖∫ y, K x y (ψ y) ∂μ‖ₑ ∂ν ≤ B * ∫⁻ y, ‖ψ y‖ₑ ∂μ := by
  refine (hψ.lintegral_eNorm_integral_le_of_integral_eq_zero h0 hK).trans ?_
  rw [← lintegral_const_mul'' _ hψ.1.eNorm]
  refine lintegral_mono_ae <| hB.mono fun y hy ↦ ?_
  by_cases h : ψ y = 0
  · simp [h]
  · gcongr
    exact hy h

/-- `ContinuousLinearMap.integral_sub_comp_of_integral_eq_zero` for a continuous additive map `T`,
which is automatically real-linear. -/
private theorem integral_sub_map_of_integral_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : F →+ E)
    (hT : Continuous T) {ψ : α → F} (hψ : Integrable ψ μ) (h0 : ∫ x, ψ x ∂μ = 0) (f : α → E) :
    ∫ x, (f x - T (ψ x)) ∂μ = ∫ x, f x ∂μ := by
  simpa only [AddMonoidHom.coe_toRealLinearMap] using
    ContinuousLinearMap.integral_sub_comp_of_integral_eq_zero (T.toRealLinearMap hT) hψ h0 f

/-- If a scalar function `ψ` is integrable with `∫ ψ = 0`, then `∫ ψ • (f - c) = ∫ ψ • f` for every
vector-valued function `f` and every constant vector `c`. The scalars form a complete normed ring
that is a real normed space, for instance `ℝ` or `ℂ`. Integrability of `ψ • f` is not assumed:
without it, both integrals are `0` by convention. -/
theorem integral_smul_sub_const_of_integral_eq_zero {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedSpace ℝ 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E]
    [ContinuousSMul 𝕜 E] {ψ : α → 𝕜} (hψ : Integrable ψ μ) (h0 : ∫ x, ψ x ∂μ = 0) (f : α → E)
    (c : E) : ∫ x, ψ x • (f x - c) ∂μ = ∫ x, ψ x • f x ∂μ := by
  have hc : Continuous (AddMonoidHom.mk' (fun a : 𝕜 ↦ a • c) fun a b ↦ add_smul a b c) := by
    simp only [AddMonoidHom.mk'_apply]
    fun_prop
  have h := integral_sub_map_of_integral_eq_zero (E := E) (F := 𝕜) _ hc hψ h0 fun x ↦ ψ x • f x
  simpa only [smul_sub, AddMonoidHom.mk'_apply] using h

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A] {ψ : α → A}

/-- If `ψ` is integrable with `∫ ψ = 0`, then `∫ ψ * (f - c) = ∫ ψ * f` for every function `f` and
every constant `c`, with values in a normed ring that is a real normed space. Integrability of
`ψ * f` is not assumed: without it, both integrals are `0` by convention. -/
theorem integral_mul_sub_const_of_integral_eq_zero (hψ : Integrable ψ μ) (h0 : ∫ x, ψ x ∂μ = 0)
    (f : α → A) (c : A) : ∫ x, ψ x * (f x - c) ∂μ = ∫ x, ψ x * f x ∂μ := by
  by_cases hA : CompleteSpace A
  · have hc : Continuous (AddMonoidHom.mulRight c) := by
      simpa only [AddMonoidHom.coe_mulRight] using continuous_mul_const c
    have h := integral_sub_map_of_integral_eq_zero (E := A) (F := A) _ hc hψ h0 fun x ↦ ψ x * f x
    simpa only [mul_sub, AddMonoidHom.coe_mulRight] using h
  · simp only [integral_of_not_completeSpace hA]

/-- If `ψ` is integrable with `∫ ψ = 0`, then `∫ (f - c) * ψ = ∫ f * ψ` for every function `f` and
every constant `c`, with values in a normed ring that is a real normed space. Integrability of
`f * ψ` is not assumed: without it, both integrals are `0` by convention. -/
theorem integral_sub_const_mul_of_integral_eq_zero (hψ : Integrable ψ μ) (h0 : ∫ x, ψ x ∂μ = 0)
    (f : α → A) (c : A) : ∫ x, (f x - c) * ψ x ∂μ = ∫ x, f x * ψ x ∂μ := by
  by_cases hA : CompleteSpace A
  · have hc : Continuous (AddMonoidHom.mulLeft c) := by
      simpa only [AddMonoidHom.coe_mulLeft] using continuous_const_mul c
    have h := integral_sub_map_of_integral_eq_zero (E := A) (F := A) _ hc hψ h0 fun x ↦ f x * ψ x
    simpa only [sub_mul, AddMonoidHom.coe_mulLeft] using h
  · simp only [integral_of_not_completeSpace hA]

/-- If `ψ` is integrable on `B`, vanishes almost everywhere off `B`, and has total integral zero,
then `∫ φ * ψ = ∫_B (φ - c) * ψ` for every function `φ` and constant `c`. Integrability of
`φ * ψ` is not assumed: without it, both integrals are `0` by convention. -/
theorem integral_mul_eq_setIntegral_sub_const_mul {B : Set α}
    (hψ : IntegrableOn ψ B μ) (hsupp : ∀ᵐ x ∂μ, x ∉ B → ψ x = 0)
    (h0 : ∫ x, ψ x ∂μ = 0) (φ : α → A) (c : A) :
    ∫ x, φ x * ψ x ∂μ = ∫ x in B, (φ x - c) * ψ x ∂μ := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := B)
    (hsupp.mono fun x hx hxB ↦ by rw [hx hxB, mul_zero]),
    integral_sub_const_mul_of_integral_eq_zero hψ
      ((setIntegral_eq_integral_of_ae_compl_eq_zero hsupp).trans h0) φ c]

end MeasureTheory
