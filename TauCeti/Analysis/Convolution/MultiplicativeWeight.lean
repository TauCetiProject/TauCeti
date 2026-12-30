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

For functions integrated over arbitrary `s` and measurable `t`, the integral identity holds
over any set containing `t + s`. In particular, one may take all three sets to be the same
measurable set closed under addition, such as an open convex cone.

## Main statements

* `MeasureTheory.smul_convolution_smul`: `(w • f) ⋆ (w • g) = w • (f ⋆ g)`.
* `MeasureTheory.integrable_smul_convolution`: `w • (f ⋆ g)` is integrable.
* `MeasureTheory.integral_smul_convolution`: `∫ w • (f ⋆ g) = L (∫ w • f) (∫ w • g)`.
* `MeasureTheory.ae_convolutionExistsAt_of_integrable_smul`: `f ⋆ g` exists almost everywhere.
* `MeasureTheory.ae_integrableOn_bilinear_sub_of_integrableOn_smul`: almost everywhere convergence
  for arbitrary sets `s` and `t`.
* `MeasureTheory.integrable_smul_setIntegral_bilinear_sub`: weighted integrability for arbitrary
  `s` and measurable `t`.
* `MeasureTheory.setIntegral_smul_setIntegral_bilinear_sub`: the identity for `RCLike` scalars,
  arbitrary `s`, measurable `t`, and an integration set containing `t + s`.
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

variable {s t : Set G}

private theorem ae_integrableOn_bilinear_sub_of_measurableSet
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hw : ∀ x y, w (x + y) = w x * w y) (hw₀ : ∀ x, w x ≠ 0)
    (hf : IntegrableOn (fun x ↦ w x • f x) s ν) (hg : IntegrableOn (fun x ↦ w x • g x) t μ) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ L (f y) (g (x - y))) (s ∩ (fun y ↦ x - y) ⁻¹' t) ν := by
  filter_upwards [ae_convolutionExistsAt_of_integrable_smul L hw hw₀
    ((integrable_smul_indicator_iff (w := w) hs.nullMeasurableSet).2 hf)
    ((integrable_smul_indicator_iff (w := w) ht.nullMeasurableSet).2 hg)] with x hx
  have hm := hs.inter (ht.preimage (measurable_const_sub x))
  exact (convolutionExistsAt_indicator_iff hm.nullMeasurableSet).mp hx

/-- For right-invariant s-finite `μ` and s-finite `ν`, let `w` be multiplicative and nonvanishing.
If `w • f` and `w • g` are integrable on `s` and `t` against `ν` and `μ` respectively, then for
`μ`-almost every `x`, the function `y ↦ L (f y) (g (x - y))` is `ν`-integrable on the set of
`y` with `y ∈ s` and `x - y ∈ t`. -/
theorem ae_integrableOn_bilinear_sub_of_integrableOn_smul (hw : ∀ x y, w (x + y) = w x * w y)
    (hw₀ : ∀ x, w x ≠ 0) (hf : IntegrableOn (fun x ↦ w x • f x) s ν)
    (hg : IntegrableOn (fun x ↦ w x • g x) t μ) :
    ∀ᵐ x ∂μ, IntegrableOn (fun y ↦ L (f y) (g (x - y))) (s ∩ (fun y ↦ x - y) ⁻¹' t) ν := by
  have hf' : IntegrableOn (fun x ↦ w x • f x) (toMeasurable ν s) ν := by
    rwa [IntegrableOn, Measure.restrict_toMeasurable_of_sfinite]
  have hg' : IntegrableOn (fun x ↦ w x • g x) (toMeasurable μ t) μ := by
    rwa [IntegrableOn, Measure.restrict_toMeasurable_of_sfinite]
  filter_upwards [ae_integrableOn_bilinear_sub_of_measurableSet L
    (measurableSet_toMeasurable ν s)
    (measurableSet_toMeasurable μ t) hw hw₀ hf' hg'] with x hx
  exact hx.mono_set fun _ hy ↦ ⟨subset_toMeasurable ν s hy.1, subset_toMeasurable μ t hy.2⟩

omit [SFinite ν] in
private theorem convolution_restrict_indicator [NormedSpace ℝ F] (ht : MeasurableSet t) (x : G) :
    (f ⋆[L, ν.restrict s] t.indicator g) x =
      ∫ y in s ∩ (fun y ↦ x - y) ⁻¹' t, L (f y) (g (x - y)) ∂ν := by
  rw [convolution_def, ← setIntegral_indicator (ht.preimage (measurable_const_sub x))]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Set.indicator_comp_right (fun z ↦ x - z), map_indicator]
  rfl

/-- For right-invariant s-finite `μ` and s-finite `ν`, let `w` be multiplicative, with
`w • f` and `w • g` integrable on `s` and measurable `t` against `ν`, `μ` respectively. Then
`x ↦ w x • ∫ L (f y) (g (x - y)) dy`, the integral over the `y` with `y ∈ s` and `x - y ∈ t`,
is `μ`-integrable with inner measure `ν`. -/
theorem integrable_smul_setIntegral_bilinear_sub [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F]
    (ht : MeasurableSet t)
    (hw : ∀ x y, w (x + y) = w x * w y) (hf : IntegrableOn (fun x ↦ w x • f x) s ν)
    (hg : IntegrableOn (fun x ↦ w x • g x) t μ) :
    Integrable (fun x ↦ w x • ∫ y in s ∩ (fun y ↦ x - y) ⁻¹' t, L (f y) (g (x - y)) ∂ν) μ :=
  (integrable_smul_convolution L hw hf
    ((integrable_smul_indicator_iff (w := w) ht.nullMeasurableSet).2 hg)).congr
    (.of_forall fun x ↦ congrArg (w x • ·)
      (convolution_restrict_indicator L (s := s) (ν := ν) (f := f) (g := g) ht x))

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

variable {s t u : Set G}

/-- **The convolution theorem for zero extensions.** For `RCLike` scalars, complete input
and output spaces, right-invariant s-finite `μ` and s-finite `ν`, let `w` be multiplicative and
`w • f`, `w • g` integrable on `s`, measurable `t` against `ν`, `μ` respectively. The weighted
convolution integrates over any set containing `t + s` to `L` applied to the two weighted
integrals. -/
theorem setIntegral_smul_setIntegral_bilinear_sub [NormedSpace ℝ E] [NormedSpace ℝ E']
    [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F]
    (ht : MeasurableSet t)
    (hu : t + s ⊆ u) (hw : ∀ x y, w (x + y) = w x * w y)
    (hf : IntegrableOn (fun x ↦ w x • f x) s ν) (hg : IntegrableOn (fun x ↦ w x • g x) t μ) :
    ∫ x in u, w x • ∫ y in s ∩ (fun y ↦ x - y) ⁻¹' t, L (f y) (g (x - y)) ∂ν ∂μ =
      L (∫ x in s, w x • f x ∂ν) (∫ x in t, w x • g x ∂μ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
  · have h := integral_smul_convolution L hw hf
      ((integrable_smul_indicator_iff (w := w) ht.nullMeasurableSet).2 hg)
    simpa only [convolution_restrict_indicator L ht, ← Set.indicator_smul_apply,
      integral_indicator ht] using h
  have hempty : s ∩ (fun y ↦ x - y) ⁻¹' t = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy ↦ hx (hu ?_)
    exact ⟨x - y, hy.2, y, hy.1, sub_add_cancel x y⟩
  rw [hempty, setIntegral_empty, smul_zero]

end Integral

end MeasureTheory
