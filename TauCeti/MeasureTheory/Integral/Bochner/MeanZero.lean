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
* `MeasureTheory.integral_smul_sub_const_of_integral_eq_zero`: `∫ ψ • (f - c) = ∫ ψ • f`.
* `MeasureTheory.integral_mul_sub_const_of_integral_eq_zero`: `∫ ψ * (f - c) = ∫ ψ * f`.
* `MeasureTheory.integral_sub_const_mul_of_integral_eq_zero`: `∫ (f - c) * ψ = ∫ f * ψ`.
-/

public section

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

end MeasureTheory
