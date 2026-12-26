/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution

/-!
# Convolution against a multiplicative weight

Let `w : G → 𝕜` be a multiplicative weight on an additive group, `w (x + y) = w x * w y`, such as
`x ↦ exp (-⟪z, x⟫)` on a vector space. Multiplying both factors of a convolution by `w`
multiplies the convolution by `w`: `(w • f) ⋆ (w • g) = w • (f ⋆ g)`. Consequently, if `w • f`
and `w • g` are integrable, then `w • (f ⋆ g)` is integrable and its integral is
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

variable {𝕜 G E E' F : Type*} [RCLike 𝕜] [AddGroup G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] E' →L[𝕜] F)
  {μ : Measure G} {w : G → 𝕜} {f : G → E} {g : G → E'}

/-- Multiplying both factors of a convolution by a multiplicative weight multiplies the
convolution by the weight: `(w • f) ⋆ (w • g) = w • (f ⋆ g)` at every point. -/
theorem smul_convolution_smul [NormedSpace ℝ F] (hw : ∀ x y, w (x + y) = w x * w y) (x : G) :
    ((fun t ↦ w t • f t) ⋆[L, μ] fun t ↦ w t • g t) x = w x • (f ⋆[L, μ] g) x := by
  simp only [convolution_def, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul]
  -- `w t * w (x - t) = w (x - t + t) = w x`.
  simp only [← hw, sub_add_cancel]
  exact integral_smul (w x) _

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddRightInvariant]

/-- If `w` is a multiplicative weight and `w • f`, `w • g` are integrable, then `w • (f ⋆ g)` is
integrable. -/
theorem integrable_smul_convolution [NormedSpace ℝ F] (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : Integrable (fun t ↦ w t • f t) μ) (hg : Integrable (fun t ↦ w t • g t) μ) :
    Integrable (fun x ↦ w x • (f ⋆[L, μ] g) x) μ :=
  (hf.integrable_convolution L hg).congr (.of_forall (smul_convolution_smul L hw))

/-- **The convolution theorem for a multiplicative weight.** If `w` is a multiplicative weight and
`w • f`, `w • g` are integrable, then `∫ w • (f ⋆ g) = L (∫ w • f) (∫ w • g)`. -/
theorem integral_smul_convolution [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : Integrable (fun t ↦ w t • f t) μ) (hg : Integrable (fun t ↦ w t • g t) μ) :
    ∫ x, w x • (f ⋆[L, μ] g) x ∂μ = L (∫ t, w t • f t ∂μ) (∫ t, w t • g t ∂μ) := by
  rw [← integral_convolution L hf hg]
  exact integral_congr_ae (.of_forall fun x ↦ (smul_convolution_smul L hw x).symm)

/-- If `w` is a nowhere vanishing multiplicative weight and `w • f`, `w • g` are integrable, then
the convolution `f ⋆ g` exists almost everywhere. -/
theorem ae_convolutionExistsAt_of_integrable_smul (hw : ∀ x y, w (x + y) = w x * w y)
    (hw₀ : ∀ x, w x ≠ 0) (hf : Integrable (fun t ↦ w t • f t) μ)
    (hg : Integrable (fun t ↦ w t • g t) μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
  filter_upwards [hf.ae_convolution_exists L hg] with x hx
  -- The weighted integrand is `w x` times the unweighted one.
  have h (t : G) : L (w t • f t) (w (x - t) • g (x - t)) = w x • L (f t) (g (x - t)) := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← hw, sub_add_cancel]
  unfold ConvolutionExistsAt at hx ⊢
  simp only [h] at hx
  refine (hx.smul (w x)⁻¹).congr (.of_forall fun t ↦ ?_)
  rw [Pi.smul_apply, smul_smul, inv_mul_cancel₀ (hw₀ x), one_smul]

/-! ### Convolution over a subsemigroup -/

section Subsemigroup

variable {Ω : Set G} {f g : G → 𝕜}

omit [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddRightInvariant] in
-- Integrability of `w f` on `Ω` is integrability of `w` times the extension of `f` by zero.
private theorem integrable_smul_indicator (hΩ : MeasurableSet Ω)
    (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ) :
    Integrable (fun x ↦ w x • Ω.indicator f x) μ := by
  simp_rw [smul_eq_mul, ← Set.indicator_mul_right]
  exact (integrable_indicator_iff hΩ).2 hf

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ]
  [μ.IsAddRightInvariant] in
-- The integrand of the convolution of the extensions of `g` and `f` by zero off `Ω` is that of
-- the integral of `f (x - y) * g y` over the `y` with `y ∈ Ω` and `x - y ∈ Ω`.
private theorem flip_mul_indicator_eq_indicator (x y : G) :
    (ContinuousLinearMap.mul 𝕜 𝕜).flip (Ω.indicator g y) (Ω.indicator f (x - y)) =
      Set.indicator {y | y ∈ Ω ∧ x - y ∈ Ω} (fun y ↦ f (x - y) * g y) y := by
  classical
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', Set.indicator_apply,
    Set.mem_ofPred_eq]
  split_ifs <;> simp_all

omit [SFinite μ] [μ.IsAddRightInvariant] in
private theorem measurableSet_mem_and_sub_mem (hΩ : MeasurableSet Ω) (x : G) :
    MeasurableSet {y | y ∈ Ω ∧ x - y ∈ Ω} := by
  have h : Measurable fun y : G ↦ x - y := by
    simp_rw [sub_eq_add_neg]
    exact measurable_neg.const_add x
  exact hΩ.inter (hΩ.preimage h)

-- The case of a measurable set `Ω`.
private theorem ae_integrableOn_sub_mul_of_measurableSet (hΩ : MeasurableSet Ω)
    (hw : ∀ x y, w (x + y) = w x * w y) (hw₀ : ∀ x, w x ≠ 0)
    (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ) (hg : IntegrableOn (fun x ↦ w x * g x) Ω μ) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ f (x - y) * g y) {y | y ∈ Ω ∧ x - y ∈ Ω} μ := by
  filter_upwards [ae_convolutionExistsAt_of_integrable_smul (ContinuousLinearMap.mul 𝕜 𝕜).flip
    hw hw₀ (integrable_smul_indicator hΩ hg) (integrable_smul_indicator hΩ hf)] with x hx
  rw [← integrable_indicator_iff (measurableSet_mem_and_sub_mem hΩ x)]
  exact hx.congr (.of_forall (flip_mul_indicator_eq_indicator x))

/-- Let `w` be a nowhere vanishing multiplicative weight and let `w f` and `w g` be integrable on
a set `Ω`. Then for almost every `x`, the function `y ↦ f (x - y) g y` is integrable on the set of
`y` with `y ∈ Ω` and `x - y ∈ Ω`. -/
theorem ae_integrableOn_sub_mul_of_integrableOn_mul (hw : ∀ x y, w (x + y) = w x * w y)
    (hw₀ : ∀ x, w x ≠ 0) (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ)
    (hg : IntegrableOn (fun x ↦ w x * g x) Ω μ) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ f (x - y) * g y) {y | y ∈ Ω ∧ x - y ∈ Ω} μ := by
  -- Pass to a measurable hull `N` of `Ω`, which has the same restricted measure.
  have hN : μ.restrict (toMeasurable μ Ω) = μ.restrict Ω :=
    Measure.restrict_toMeasurable_of_sfinite Ω
  filter_upwards [ae_integrableOn_sub_mul_of_measurableSet (f := f) (g := g)
    (measurableSet_toMeasurable μ Ω) hw hw₀ (by rwa [IntegrableOn, hN])
    (by rwa [IntegrableOn, hN])] with x hx
  refine hx.mono_set fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq] at hy ⊢
  exact ⟨subset_toMeasurable μ Ω hy.1, subset_toMeasurable μ Ω hy.2⟩

omit [SFinite μ] [μ.IsAddRightInvariant] in
-- The convolution of the extensions of `g` and `f` by zero is the set integral.
private theorem convolution_indicator (hΩ : MeasurableSet Ω) (x : G) :
    (Ω.indicator g ⋆[(ContinuousLinearMap.mul 𝕜 𝕜).flip, μ] Ω.indicator f) x =
      ∫ y in {y | y ∈ Ω ∧ x - y ∈ Ω}, f (x - y) * g y ∂μ := by
  rw [convolution_def, ← integral_indicator (measurableSet_mem_and_sub_mem hΩ x)]
  exact integral_congr_ae (.of_forall (flip_mul_indicator_eq_indicator x))

/-- Let `w` be a multiplicative weight and let `w f` and `w g` be integrable on a measurable set
`Ω`. Then `x ↦ w x ∫ f (x - y) g y dy`, the integral over the `y` with `y ∈ Ω` and `x - y ∈ Ω`,
is integrable. -/
theorem integrable_mul_setIntegral_sub_mul (hΩ : MeasurableSet Ω)
    (hw : ∀ x y, w (x + y) = w x * w y) (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ)
    (hg : IntegrableOn (fun x ↦ w x * g x) Ω μ) :
    Integrable (fun x ↦ w x * ∫ y in {y | y ∈ Ω ∧ x - y ∈ Ω}, f (x - y) * g y ∂μ) μ :=
  (integrable_smul_convolution (ContinuousLinearMap.mul 𝕜 𝕜).flip hw
    (integrable_smul_indicator hΩ hg) (integrable_smul_indicator hΩ hf)).congr
    (.of_forall fun x ↦ by simp only [smul_eq_mul, convolution_indicator hΩ])

/-- **The convolution theorem over a subsemigroup.** Let `Ω` be a measurable set closed under
addition, `w` a multiplicative weight, and let `w f` and `w g` be integrable on `Ω`. Then
`∫_Ω w x ∫_{y ∈ Ω, x - y ∈ Ω} f (x - y) g y dy dx = (∫_Ω w f) (∫_Ω w g)`. -/
theorem integral_mul_setIntegral_sub_mul (hΩ : MeasurableSet Ω)
    (hΩ' : ∀ x ∈ Ω, ∀ y ∈ Ω, x + y ∈ Ω) (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : IntegrableOn (fun x ↦ w x * f x) Ω μ) (hg : IntegrableOn (fun x ↦ w x * g x) Ω μ) :
    ∫ x in Ω, w x * ∫ y in {y | y ∈ Ω ∧ x - y ∈ Ω}, f (x - y) * g y ∂μ ∂μ =
      (∫ x in Ω, w x * f x ∂μ) * ∫ x in Ω, w x * g x ∂μ := by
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
