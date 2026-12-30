/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convolution.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntegrableOn

/-!
# Convolution against a multiplicative weight

Let `w : G → 𝕜` be a multiplicative weight on an additive group, `w (x + y) = w x * w y`, such as
`x ↦ exp (-⟪z, x⟫)` on a vector space. Multiplying both factors of a convolution by `w`
multiplies the convolution by `w`: `(w • f) ⋆ (w • g) = w • (f ⋆ g)`.
This identity holds for any measure.

For the analytic conclusions, let `ν` be an s-finite convolution measure and `μ` a right-invariant
s-finite measure for the outer integral. If `w • f` and `w • g` are integrable against `ν` and
`μ` respectively, then `w • (f ⋆ g)` is integrable against `μ`. If `w` never vanishes, the
convolution exists almost everywhere. For `RCLike` scalars and complete input and output spaces,
the integral is `L (∫ w • f) (∫ w • g)`.

For scalar functions supported on measurable sets `s` and `t`, the integral identity holds
over any set containing `s + t`. In particular, one may take all three sets to be the same
measurable set closed under addition, such as an open convex cone.

## Main statements

* `MeasureTheory.smul_convolution_smul`: `(w • f) ⋆ (w • g) = w • (f ⋆ g)`.
* `MeasureTheory.integrable_smul_convolution`: `w • (f ⋆ g)` is integrable.
* `MeasureTheory.integral_smul_convolution`: `∫ w • (f ⋆ g) = L (∫ w • f) (∫ w • g)`.
* `MeasureTheory.ae_convolutionExistsAt_of_integrable_smul`: `f ⋆ g` exists almost everywhere.
* `MeasureTheory.ae_integrableOn_sub_mul_of_integrableOn_mul`: almost everywhere convergence
  for arbitrary sets `s` and `t`.
* `MeasureTheory.integrable_mul_setIntegral_sub_mul`: weighted integrability for measurable
  `s` and `t`.
* `MeasureTheory.integral_mul_setIntegral_sub_mul`: the integral identity for `RCLike` scalars,
  measurable `s` and `t`, and an integration set containing `s + t`.
-/

public section

open scoped Convolution Pointwise

namespace MeasureTheory

variable {G : Type*} [AddGroup G] [MeasurableSpace G] {μ ν : Measure G}

section Field

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] E' →L[𝕜] F)
  {w : G → 𝕜} {f : G → E} {g : G → E'}

omit [MeasurableSpace G] in
private theorem weighted_convolution_integrand (hw : ∀ x y, w (x + y) = w x * w y) (x t : G) :
    L (w t • f t) (w (x - t) • g (x - t)) = w x • L (f t) (g (x - t)) := by
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← hw, sub_add_cancel]

/-- At a point where the multiplicative weight is nonzero, weighting both factors
preserves and reflects absolute convergence of the convolution. -/
theorem convolutionExistsAt_smul_iff (hw : ∀ x y, w (x + y) = w x * w y) {x : G}
    (hx : w x ≠ 0) :
    ConvolutionExistsAt (fun t ↦ w t • f t) (fun t ↦ w t • g t) x L μ ↔
      ConvolutionExistsAt f g x L μ := by
  simp only [ConvolutionExistsAt, weighted_convolution_integrand L hw]
  exact integrable_fun_smul_iff hx _

/-- Multiplying both factors of a convolution by a multiplicative weight multiplies the
convolution by the weight: `(w • f) ⋆ (w • g) = w • (f ⋆ g)` at every point for any measure. -/
theorem smul_convolution_smul [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F]
    (hw : ∀ x y, w (x + y) = w x * w y) (x : G) :
    ((fun t ↦ w t • f t) ⋆[L, μ] fun t ↦ w t • g t) x = w x • (f ⋆[L, μ] g) x := by
  simp only [convolution_def, weighted_convolution_integrand L hw]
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
  exact (convolutionExistsAt_smul_iff L hw (hw₀ x)).mp hx

/-! ### Convolution of zero extensions -/

section Restricted

variable {s t : Set G} {f g : G → 𝕜}

private theorem ae_integrableOn_sub_mul_of_measurableSet
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hw : ∀ x y, w (x + y) = w x * w y) (hw₀ : ∀ x, w x ≠ 0)
    (hf : IntegrableOn (fun x ↦ w x * f x) s μ) (hg : IntegrableOn (fun x ↦ w x * g x) t ν) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ f (x - y) * g y) {y | y ∈ t ∧ x - y ∈ s} ν := by
  filter_upwards [ae_convolutionExistsAt_of_integrable_smul (ContinuousLinearMap.mul 𝕜 𝕜).flip
    hw hw₀
    ((integrable_smul_indicator_iff (w := w) ht).2 hg)
    ((integrable_smul_indicator_iff (w := w) hs).2 hf)] with x hx
  exact (convolutionExistsAt_indicator_iff (ht.inter (hs.preimage (measurable_const_sub x)))).mp hx

/-- For right-invariant s-finite `μ` and s-finite `ν`, let `w` be multiplicative and nonvanishing.
If `w f` and `w g` are integrable on `s` and `t` against `μ` and `ν` respectively, then for
`μ`-almost every `x`, the function `y ↦ f (x - y) g y` is `ν`-integrable on the set of
`y` with `y ∈ t` and `x - y ∈ s`. -/
theorem ae_integrableOn_sub_mul_of_integrableOn_mul (hw : ∀ x y, w (x + y) = w x * w y)
    (hw₀ : ∀ x, w x ≠ 0) (hf : IntegrableOn (fun x ↦ w x * f x) s μ)
    (hg : IntegrableOn (fun x ↦ w x * g x) t ν) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ f (x - y) * g y) {y | y ∈ t ∧ x - y ∈ s} ν := by
  have hf' : IntegrableOn (fun x ↦ w x * f x) (toMeasurable μ s) μ := by
    rwa [IntegrableOn, Measure.restrict_toMeasurable_of_sfinite]
  have hg' : IntegrableOn (fun x ↦ w x * g x) (toMeasurable ν t) ν := by
    rwa [IntegrableOn, Measure.restrict_toMeasurable_of_sfinite]
  filter_upwards [ae_integrableOn_sub_mul_of_measurableSet (measurableSet_toMeasurable μ s)
    (measurableSet_toMeasurable ν t) hw hw₀ hf' hg'] with x hx
  exact hx.mono_set fun _ hy ↦ ⟨subset_toMeasurable ν t hy.1, subset_toMeasurable μ s hy.2⟩

/-- For right-invariant s-finite `μ` and s-finite `ν`, let `w` be multiplicative and `w f`, `w g`
integrable on measurable sets `s` and `t` against `μ`, `ν` respectively. Then
`x ↦ w x ∫ f (x - y) g y dy`, the integral over the `y` with `y ∈ t` and `x - y ∈ s`,
is `μ`-integrable with inner measure `ν`. -/
theorem integrable_mul_setIntegral_sub_mul [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜]
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hw : ∀ x y, w (x + y) = w x * w y) (hf : IntegrableOn (fun x ↦ w x * f x) s μ)
    (hg : IntegrableOn (fun x ↦ w x * g x) t ν) :
    Integrable (fun x ↦ w x * ∫ y in {y | y ∈ t ∧ x - y ∈ s}, f (x - y) * g y ∂ν) μ :=
  (integrable_smul_convolution (ContinuousLinearMap.mul 𝕜 𝕜).flip hw
    ((integrable_smul_indicator_iff (w := w) ht).2 hg)
    ((integrable_smul_indicator_iff (w := w) hs).2 hf)).congr
    (.of_forall fun x ↦ congrArg (w x * ·)
      (convolution_indicator (L := (ContinuousLinearMap.mul 𝕜 𝕜).flip)
        (f := g) (g := f) (μ := ν) (ht.inter (hs.preimage (measurable_const_sub x)))))

end Restricted

end Field

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
  {𝕜 : Type*} [RCLike 𝕜] {w : G → 𝕜}

section Integral

variable {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] E' →L[𝕜] F)
  {f : G → E} {g : G → E'}

/-- **The convolution theorem for a multiplicative weight.** For `RCLike` scalars, complete
input and output spaces, s-finite `ν` and
right-invariant s-finite `μ`, if `w` is multiplicative and `w • f`, `w • g` are integrable against
`ν`, `μ` respectively, then `∫ w • (f ⋆ g) = L (∫ w • f) (∫ w • g)`. -/
theorem integral_smul_convolution [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : Integrable (fun t ↦ w t • f t) ν) (hg : Integrable (fun t ↦ w t • g t) μ) :
    ∫ x, w x • (f ⋆[L, ν] g) x ∂μ = L (∫ t, w t • f t ∂ν) (∫ t, w t • g t ∂μ) := by
  rw [← integral_convolution L hf hg]
  exact integral_congr_ae (.of_forall fun x ↦ (smul_convolution_smul L hw x).symm)

end Integral

section Restricted

variable {s t u : Set G} {f g : G → 𝕜}

/-- **The convolution theorem for zero extensions.** For `RCLike` scalars, right-invariant
s-finite `μ` and s-finite `ν`, let `w` be multiplicative and `w f`, `w g` integrable on measurable
sets `s`, `t` against `μ`, `ν` respectively. The weighted convolution integrates over any set
containing `s + t` to the product of the two weighted integrals. -/
theorem integral_mul_setIntegral_sub_mul (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hu : s + t ⊆ u) (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : IntegrableOn (fun x ↦ w x * f x) s μ) (hg : IntegrableOn (fun x ↦ w x * g x) t ν) :
    ∫ x in u, w x * ∫ y in {y | y ∈ t ∧ x - y ∈ s}, f (x - y) * g y ∂ν ∂μ =
      (∫ x in s, w x * f x ∂μ) * ∫ x in t, w x * g x ∂ν := by
  let L := (ContinuousLinearMap.mul 𝕜 𝕜).flip
  have heq (x : G) : (t.indicator g ⋆[L, ν] s.indicator f) x =
      ∫ y in {y | y ∈ t ∧ x - y ∈ s}, f (x - y) * g y ∂ν :=
    convolution_indicator (ht.inter (hs.preimage (measurable_const_sub x)))
  simp_rw [← heq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
  · have h := integral_smul_convolution L hw
      ((integrable_smul_indicator_iff (w := w) ht).2 hg)
      ((integrable_smul_indicator_iff (w := w) hs).2 hf)
    simp only [smul_eq_mul, ← Set.indicator_mul_right, integral_indicator hs,
      integral_indicator ht] at h
    exact h
  have hsub : Function.support (t.indicator g ⋆[L, ν] s.indicator f) ⊆ u :=
    (support_convolution_subset_swap L).trans <|
      (Set.add_subset_add Set.support_indicator_subset Set.support_indicator_subset).trans hu
  rw [Function.notMem_support.mp (mt (@hsub x) hx), mul_zero]

end Restricted

end MeasureTheory
