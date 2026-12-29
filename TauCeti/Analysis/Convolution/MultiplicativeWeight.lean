/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convolution.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution against a multiplicative weight

Let `w : G → 𝕜` be a multiplicative weight on an additive group, `w (x + y) = w x * w y`, such as
`x ↦ exp (-⟪z, x⟫)` on a vector space. Multiplying both factors of a convolution by `w`
multiplies the convolution by `w`: `(w • f) ⋆ (w • g) = w • (f ⋆ g)`.
This identity holds for any measure.

For the analytic conclusions, let `ν` be an s-finite convolution measure and `μ` a right-invariant
s-finite outer measure. If `w • f`
and `w • g` are integrable against `ν` and `μ` respectively,
then `w • (f ⋆ g)` is integrable against `μ` and its integral is
`L (∫ w • f) (∫ w • g)`; and if `w` does not vanish, the convolution `f ⋆ g` exists almost
everywhere. With `w x = exp (-⟪z, x⟫)` this is the convolution theorem for Laplace transforms.

For scalar functions and a set `Ω` closed under addition, such as a convex cone, applying this to
the extensions of `f` and `g` by zero off `Ω` gives the convolution theorem for the convolution
`x ↦ ∫ f (x - y) g y dy` over the `y` with `y ∈ Ω` and `x - y ∈ Ω`, with all integrals over `Ω`.

## Main statements

* `MeasureTheory.smul_convolution_smul`: `(w • f) ⋆ (w • g) = w • (f ⋆ g)`.
* `MeasureTheory.integrable_smul_convolution`: `w • (f ⋆ g)` is integrable.
* `MeasureTheory.integral_smul_convolution`: `∫ w • (f ⋆ g) = L (∫ w • f) (∫ w • g)`.
* `MeasureTheory.ae_convolutionExistsAt_of_integrable_smul`: `f ⋆ g` exists almost everywhere.
* `MeasureTheory.ae_integrableOn_sub_mul_of_integrableOn_mul`,
  `MeasureTheory.integrable_mul_setIntegral_sub_mul`,
  `MeasureTheory.integral_mul_setIntegral_sub_mul`: the same three facts for the convolution over
  a set `Ω`; the last one, the convolution theorem, asks `Ω` to be measurable and closed under
  addition.
-/

public section

open scoped Convolution

namespace MeasureTheory

variable {G : Type*} [AddGroup G] [MeasurableSpace G] {μ ν : Measure G}

section Field

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] E' →L[𝕜] F)
  {w : G → 𝕜} {f : G → E} {g : G → E'}

/-- Multiplying both factors of a convolution by a multiplicative weight multiplies the
convolution by the weight: `(w • f) ⋆ (w • g) = w • (f ⋆ g)` at every point for any measure. -/
theorem smul_convolution_smul [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F]
    (hw : ∀ x y, w (x + y) = w x * w y) (x : G) :
    ((fun t ↦ w t • f t) ⋆[L, μ] fun t ↦ w t • g t) x = w x • (f ⋆[L, μ] g) x := by
  simp only [convolution_def, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul]
  -- `w t * w (x - t) = w (x - t + t) = w x`.
  simp only [← hw, sub_add_cancel]
  exact integral_smul (w x) _

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]

/-- For s-finite `ν` and right-invariant s-finite `μ`, if `w` is a multiplicative weight and
`w • f`, `w • g` are integrable against `ν`, `μ` respectively, then `w • (f ⋆ g)` is
`μ`-integrable. -/
theorem integrable_smul_convolution [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F]
    (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : Integrable (fun t ↦ w t • f t) ν) (hg : Integrable (fun t ↦ w t • g t) μ) :
    Integrable (fun x ↦ w x • (f ⋆[L, ν] g) x) μ :=
  (hf.convolution_integrand L hg).integral_prod_left.congr
    (.of_forall (smul_convolution_smul L hw))

/-- For s-finite `ν` and right-invariant s-finite `μ`, if `w` is multiplicative, never vanishes, and
`w • f`, `w • g` are integrable against `ν`, `μ` respectively, then
the convolution `f ⋆ g` against `ν` exists `μ`-almost everywhere. -/
theorem ae_convolutionExistsAt_of_integrable_smul (hw : ∀ x y, w (x + y) = w x * w y)
    (hw₀ : ∀ x, w x ≠ 0) (hf : Integrable (fun t ↦ w t • f t) ν)
    (hg : Integrable (fun t ↦ w t • g t) μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L ν := by
  filter_upwards [hf.ae_convolution_exists L hg] with x hx
  -- The weighted integrand is `w x` times the unweighted one.
  have h (t : G) : L (w t • f t) (w (x - t) • g (x - t)) = w x • L (f t) (g (x - t)) := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← hw, sub_add_cancel]
  unfold ConvolutionExistsAt at hx ⊢
  simp only [h] at hx
  exact (integrable_fun_smul_iff (hw₀ x) _).mp hx

/-! ### Convolution over a subsemigroup -/

section Subsemigroup

variable {Ω : Set G} {f g : G → 𝕜}

omit [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [SFinite ν]
  [μ.IsAddRightInvariant] in
-- Integrability of `w f` on `Ω` is integrability of `w` times the extension of `f` by zero.
private theorem integrable_smul_indicator (hΩ : MeasurableSet Ω)
    (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ) :
    Integrable (fun x ↦ w x • Ω.indicator f x) μ := by
  simp_rw [smul_eq_mul, ← Set.indicator_mul_right]
  exact (integrable_indicator_iff hΩ).2 hf

-- The case of a measurable set `Ω`.
private theorem ae_integrableOn_sub_mul_of_measurableSet (hΩ : MeasurableSet Ω)
    (hw : ∀ x y, w (x + y) = w x * w y) (hw₀ : ∀ x, w x ≠ 0)
    (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ) (hg : IntegrableOn (fun x ↦ w x * g x) Ω ν) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ f (x - y) * g y) {y | y ∈ Ω ∧ x - y ∈ Ω} ν := by
  filter_upwards [ae_convolutionExistsAt_of_integrable_smul (ContinuousLinearMap.mul 𝕜 𝕜).flip
    hw hw₀ (integrable_smul_indicator hΩ hg) (integrable_smul_indicator hΩ hf)] with x hx
  exact (convolutionExistsAt_indicator_iff hΩ x).mp hx

/-- For right-invariant s-finite `μ` and s-finite `ν`, let `w` be multiplicative and nonvanishing.
If `w f` and `w g` are integrable on `Ω` against `μ` and `ν` respectively, then for `μ`-almost
every `x`, the function `y ↦ f (x - y) g y` is `ν`-integrable on the set of
`y` with `y ∈ Ω` and `x - y ∈ Ω`. -/
theorem ae_integrableOn_sub_mul_of_integrableOn_mul (hw : ∀ x y, w (x + y) = w x * w y)
    (hw₀ : ∀ x, w x ≠ 0) (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ)
    (hg : IntegrableOn (fun x ↦ w x * g x) Ω ν) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ f (x - y) * g y) {y | y ∈ Ω ∧ x - y ∈ Ω} ν := by
  -- Intersect the two measurable hulls so both weighted factors remain integrable.
  have hf' : IntegrableOn (fun x ↦ w x * f x) (toMeasurable μ Ω) μ := by
    rwa [IntegrableOn, Measure.restrict_toMeasurable_of_sfinite]
  have hg' : IntegrableOn (fun x ↦ w x * g x) (toMeasurable ν Ω) ν := by
    rwa [IntegrableOn, Measure.restrict_toMeasurable_of_sfinite]
  have hΩ := (measurableSet_toMeasurable μ Ω).inter (measurableSet_toMeasurable ν Ω)
  have hsub := Set.subset_inter (subset_toMeasurable μ Ω) (subset_toMeasurable ν Ω)
  filter_upwards [ae_integrableOn_sub_mul_of_measurableSet hΩ hw hw₀
    (hf'.mono_set Set.inter_subset_left) (hg'.mono_set Set.inter_subset_right)] with x hx
  exact hx.mono_set fun _ hy ↦ ⟨hsub hy.1, hsub hy.2⟩

/-- For right-invariant s-finite `μ` and s-finite `ν`, let `w` be multiplicative and `w f`, `w g`
integrable on a measurable set `Ω` against `μ`, `ν` respectively. Then
`x ↦ w x ∫ f (x - y) g y dy`, the integral over the `y` with `y ∈ Ω` and `x - y ∈ Ω`,
is `μ`-integrable with inner measure `ν`. -/
theorem integrable_mul_setIntegral_sub_mul [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜]
    (hΩ : MeasurableSet Ω)
    (hw : ∀ x y, w (x + y) = w x * w y) (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ)
    (hg : IntegrableOn (fun x ↦ w x * g x) Ω ν) :
    Integrable (fun x ↦ w x * ∫ y in {y | y ∈ Ω ∧ x - y ∈ Ω}, f (x - y) * g y ∂ν) μ :=
  (integrable_smul_convolution (ContinuousLinearMap.mul 𝕜 𝕜).flip hw
    (integrable_smul_indicator hΩ hg) (integrable_smul_indicator hΩ hf)).congr
    (.of_forall fun x ↦ by simp only [smul_eq_mul, convolution_indicator hΩ])

end Subsemigroup

end Field

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
  {𝕜 : Type*} [RCLike 𝕜] {w : G → 𝕜}

section Integral

variable {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] E' →L[𝕜] F)
  {f : G → E} {g : G → E'}

/-- **The convolution theorem for a multiplicative weight.** For s-finite `ν` and
right-invariant s-finite `μ`, if `w` is multiplicative and `w • f`, `w • g` are integrable against
`ν`, `μ` respectively, then `∫ w • (f ⋆ g) = L (∫ w • f) (∫ w • g)`. -/
theorem integral_smul_convolution [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : Integrable (fun t ↦ w t • f t) ν) (hg : Integrable (fun t ↦ w t • g t) μ) :
    ∫ x, w x • (f ⋆[L, ν] g) x ∂μ = L (∫ t, w t • f t ∂ν) (∫ t, w t • g t ∂μ) := by
  rw [← integral_convolution L hf hg]
  exact integral_congr_ae (.of_forall fun x ↦ (smul_convolution_smul L hw x).symm)

end Integral

section Subsemigroup

variable {Ω : Set G} {f g : G → 𝕜}

/-- **The convolution theorem over a subsemigroup.** For right-invariant s-finite `μ` and s-finite
`ν`, let `Ω` be measurable and closed under addition, `w` multiplicative, and `w f`, `w g`
integrable on `Ω` against `μ`, `ν` respectively. Then
`∫_Ω w x ∫_{y ∈ Ω, x - y ∈ Ω} f (x - y) g y dy dx = (∫_Ω w f) (∫_Ω w g)`. -/
theorem integral_mul_setIntegral_sub_mul (hΩ : MeasurableSet Ω)
    (hΩ' : ∀ x ∈ Ω, ∀ y ∈ Ω, x + y ∈ Ω) (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ) (hg : IntegrableOn (fun x ↦ w x * g x) Ω ν) :
    ∫ x in Ω, w x * ∫ y in {y | y ∈ Ω ∧ x - y ∈ Ω}, f (x - y) * g y ∂ν ∂μ =
      (∫ x in Ω, w x * f x ∂μ) * ∫ x in Ω, w x * g x ∂ν := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
  · have h := integral_smul_convolution (ContinuousLinearMap.mul 𝕜 𝕜).flip hw
      (integrable_smul_indicator hΩ hg) (integrable_smul_indicator hΩ hf)
    simp only [convolution_indicator hΩ, smul_eq_mul, ← Set.indicator_mul_right,
      integral_indicator hΩ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h
    exact h
  -- Off `Ω` the domain of the inner integral is empty, since `(x - y) + y = x`.
  have hempty : {y | y ∈ Ω ∧ x - y ∈ Ω} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ hx (sub_add_cancel x y ▸ hΩ' _ hy.2 _ hy.1)
  rw [hempty, Measure.restrict_empty, integral_zero_measure, mul_zero]

end Subsemigroup

end MeasureTheory
