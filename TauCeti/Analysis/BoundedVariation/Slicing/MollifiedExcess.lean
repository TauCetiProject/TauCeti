/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.BoundedVariation.Slicing.Excess
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Mollified slicing excess inequality

When a finite-volume Lebesgue-measurable set `s` has finite perimeter, testing the localized
joint slicing inequality
(`TauCeti.two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter`)
against mollified regularized gradient vector fields for a radial smooth bump `ρ` on `(ℝ ∙ e)ᗮ`
and applying Cauchy–Schwarz yields the mollified slicing excess bound
(`MeasureTheory.NullMeasurableSet.mul_integral_sqrt_sq_add_norm_fderiv_sq_add_two_mul_sq_le`):
writing `D = {y ∈ H | 0 < |s_y|}`, `v(y) = |s_y|`,
`d = mollifiedPositiveSectionWeight s e ρ = ρ ⋆ (2 · 1_D)`,
`w = mollifiedSectionLength s e ρ = ρ ⋆ v`,
`a = mollifiedSetIndicator e A ρ = ρ ⋆ 1_A`, and `M = 2 |D| + |Dv|`,

`M ∫ √(d² + ‖Dw‖²) + 2 (∫ a √d)² ≤ M P(s)`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 and §3.11, for one-dimensional variation and slicing.
* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), §1.2, for the interval-section condition.
-/

public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TestFunction
  TopologicalSpace
open scoped Convolution Distributions ENNReal Pointwise RealInnerProductSpace Topology

namespace TauCeti

section MollifiedExcess

noncomputable section

/-- Mollification `ρ ⋆ (2 · 1_D)` of twice the indicator of the positive-section set `D`. -/
def mollifiedPositiveSectionWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) : (ℝ ∙ e)ᗮ → ℝ :=
  ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
    {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}.indicator (fun _ ↦ (2 : ℝ))

/-- Formula for `mollifiedPositiveSectionWeight` as a normalized bump convolution. -/
theorem mollifiedPositiveSectionWeight_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) :
    mollifiedPositiveSectionWeight s e ρ =
      ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
        {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}.indicator
          (fun _ ↦ (2 : ℝ)) :=
  (rfl)

/-- Pointwise application formula for `mollifiedPositiveSectionWeight`. -/
theorem mollifiedPositiveSectionWeight_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) (y : (ℝ ∙ e)ᗮ) :
    mollifiedPositiveSectionWeight s e ρ y =
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
        {z : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (z : E) + t • e ∈ s}}.indicator
          (fun _ ↦ (2 : ℝ))) y :=
  (rfl)

/-- Mollification `ρ ⋆ v` of the real line-section length `v(y) = |s_y|`. -/
def mollifiedSectionLength {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) : (ℝ ∙ e)ᗮ → ℝ :=
  ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
    (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s})

/-- Formula for `mollifiedSectionLength` as a normalized bump convolution. -/
theorem mollifiedSectionLength_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) :
    mollifiedSectionLength s e ρ =
      ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
        (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) :=
  (rfl)

/-- Pointwise application formula for `mollifiedSectionLength`. -/
theorem mollifiedSectionLength_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) (y : (ℝ ∙ e)ᗮ) :
    mollifiedSectionLength s e ρ y =
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
        (fun z : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (z : E) + t • e ∈ s})) y :=
  (rfl)

/-- Mollification `ρ ⋆ 1_A` of the indicator of a transverse subset `A ⊆ (ℝ ∙ e)ᗮ`. -/
def mollifiedSetIndicator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E) (A : Set (ℝ ∙ e)ᗮ) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) : (ℝ ∙ e)ᗮ → ℝ :=
  ρ.normed volume ⋆[lsmul ℝ ℝ, volume] A.indicator (fun _ ↦ (1 : ℝ))

/-- Formula for `mollifiedSetIndicator` as a normalized bump convolution. -/
theorem mollifiedSetIndicator_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E) (A : Set (ℝ ∙ e)ᗮ) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) :
    mollifiedSetIndicator e A ρ =
      ρ.normed volume ⋆[lsmul ℝ ℝ, volume] A.indicator (fun _ ↦ (1 : ℝ)) :=
  (rfl)

/-- Pointwise application formula for `mollifiedSetIndicator`. -/
theorem mollifiedSetIndicator_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E) (A : Set (ℝ ∙ e)ᗮ) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) (y : (ℝ ∙ e)ᗮ) :
    mollifiedSetIndicator e A ρ y =
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] A.indicator (fun _ ↦ (1 : ℝ))) y :=
  (rfl)

private noncomputable abbrev mollGradW {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) : (ℝ ∙ e)ᗮ → (ℝ ∙ e)ᗮ :=
  fun y ↦ (InnerProductSpace.toDual ℝ (ℝ ∙ e)ᗮ).symm (fderiv ℝ (mollifiedSectionLength s e ρ) y)

/-- Regularized gradient-density integrand `(d² + ‖Dw‖²) / √(d² + ‖Dw‖² + δ²)`. -/
private def regGradientDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) (δ : ℝ) (y : (ℝ ∙ e)ᗮ) : ℝ :=
  (mollifiedPositiveSectionWeight s e ρ y ^ 2 +
      ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2) /
    √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
      ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)

/-- Locally integrable positive-section weight `2 · 1_D` for a null-measurable set `D`. -/
private theorem locallyIntegrable_two_mul_indicator_posSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E}
    (hD : NullMeasurableSet {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} volume) :
    LocallyIntegrable
      ({y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}.indicator (fun _ ↦ (2 : ℝ)))
      volume :=
  (locallyIntegrable_const (2 : ℝ)).mono (aestronglyMeasurable_const.indicator₀ hD)
    (.of_forall fun y ↦ by
      by_cases hy : y ∈ {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} <;> simp [hy])

/-- Integrability of the weighted positive-section indicator `2 · 1_D`. -/
theorem integrable_two_mul_indicator_posSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E)
    (hD : NullMeasurableSet {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} volume)
    (hDfin : volume {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} ≠ ∞) :
    Integrable
      ({y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}.indicator (fun _ ↦ (2 : ℝ)))
      volume :=
  (integrableOn_const hDfin).integrable_indicator₀ hD

/-- Smoothness of `mollifiedPositiveSectionWeight s e ρ`. -/
theorem contDiff_mollifiedPositiveSectionWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (hD : NullMeasurableSet {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedPositiveSectionWeight s e ρ) := by
  rw [mollifiedPositiveSectionWeight_eq]
  exact ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed
    (locallyIntegrable_two_mul_indicator_posSection hD)

/-- Smoothness of `mollifiedSectionLength s e ρ`. -/
theorem contDiff_mollifiedSectionLength {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (hv_loc : LocallyIntegrable
      (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedSectionLength s e ρ) := by
  rw [mollifiedSectionLength_eq]
  exact ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed hv_loc

/-- Integrability of `mollifiedPositiveSectionWeight s e ρ`. -/
theorem integrable_mollifiedPositiveSectionWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (hD : NullMeasurableSet {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} volume)
    (hDfin : volume {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} ≠ ∞) :
    Integrable (mollifiedPositiveSectionWeight s e ρ) volume := by
  rw [mollifiedPositiveSectionWeight_eq]
  exact ρ.integrable_normed.integrable_convolution _
    (integrable_two_mul_indicator_posSection s e hD hDfin)

/-- Integrability of `mollifiedSectionLength s e ρ`. -/
theorem integrable_mollifiedSectionLength {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (hv_int : Integrable
      (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) volume) :
    Integrable (mollifiedSectionLength s e ρ) volume := by
  rw [mollifiedSectionLength_eq]
  exact ρ.integrable_normed.integrable_convolution _ hv_int

/-- Pointwise `[0, 2]` bound for `mollifiedPositiveSectionWeight s e ρ`. -/
theorem mollifiedPositiveSectionWeight_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (hD : NullMeasurableSet {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} volume)
    (y : (ℝ ∙ e)ᗮ) :
    mollifiedPositiveSectionWeight s e ρ y ∈ Icc (0 : ℝ) 2 := by
  rw [mollifiedPositiveSectionWeight_apply]
  exact ρ.normed_convolution_indicator_mem_Icc zero_le_two
    (locallyIntegrable_two_mul_indicator_posSection hD) y

/-- Integrability of `‖fderiv ℝ (mollifiedSectionLength s e ρ) ·‖`. -/
theorem integrable_norm_fderiv_mollifiedSectionLength {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (hv_loc : LocallyIntegrable
      (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) volume)
    (hv_tv_fin : totalVariationOn volume ⊤
      (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) ≠ ∞) :
    Integrable (fun y : (ℝ ∙ e)ᗮ ↦ ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖) volume := by
  simp_rw [mollifiedSectionLength_eq]
  exact ρ.integrable_norm_fderiv_normed_convolution hv_loc hv_tv_fin

/-- Integrability of `√(mollifiedPositiveSectionWeight² + ‖Dw‖²)`. -/
theorem integrable_sqrt_mollifiedPositiveSectionWeight_sq_add_norm_fderiv_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (hD : NullMeasurableSet {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} volume)
    (hDfin : volume {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} ≠ ∞)
    (hv_loc : LocallyIntegrable
      (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) volume)
    (hv_tv_fin : totalVariationOn volume ⊤
      (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) ≠ ∞) :
    Integrable (fun y : (ℝ ∙ e)ᗮ ↦
      √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2)) volume := by
  have hcont : Continuous fun y : (ℝ ∙ e)ᗮ ↦
      √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2) :=
    Real.continuous_sqrt.comp
      (((contDiff_mollifiedPositiveSectionWeight s e ρ hD).continuous.pow 2).add
        ((((((contDiff_mollifiedSectionLength s e ρ hv_loc).of_le (by simp)).continuous_fderiv
          one_ne_zero).norm).pow 2)))
  refine ((integrable_mollifiedPositiveSectionWeight s e ρ hD hDfin).add
      (integrable_norm_fderiv_mollifiedSectionLength s e ρ hv_loc hv_tv_fin)).mono'
    hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hle := Real.div_sqrt_sq_add_sq_add_le
    (mollifiedPositiveSectionWeight s e ρ y)
    ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ (sq_nonneg (0 : ℝ))
  rw [zero_pow two_ne_zero, add_zero, Real.div_sqrt,
    abs_of_nonneg (mollifiedPositiveSectionWeight_mem_Icc s e ρ hD y).1,
    abs_of_nonneg (opNorm_nonneg _)] at hle
  exact hle

/-- Bundled measurability, finiteness, and integrability data for the line sections of `s` along
`e` and a noninterval section subset `A`. -/
structure MollifiedSetup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (e : E) (A : Set (ℝ ∙ e)ᗮ) : Prop where
  /-- The set of transverse points whose line sections have positive length is null-measurable. -/
  hD : NullMeasurableSet {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} volume
  /-- The set `A` of noninterval sections is null-measurable. -/
  hA : NullMeasurableSet A volume
  /-- The set of positive-length line sections has finite transverse measure. -/
  hDfin : volume {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} ≠ ∞
  /-- The family `A` of noninterval sections has finite transverse measure. -/
  hAfin : volume A ≠ ∞
  /-- Almost every point of `A` has positive line-section length. -/
  hAD : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
    y ∈ {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}
  /-- The section-length function has finite total variation on the hyperplane. -/
  hv_tv_fin : totalVariationOn volume ⊤
    (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) ≠ ∞
  /-- The section-length function is integrable on the hyperplane. -/
  hv_int : Integrable (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}) volume

namespace MollifiedSetup

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
  (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
include S

private theorem integrable_indicator_set :
    Integrable (A.indicator (fun _ ↦ (1 : ℝ))) volume :=
  (integrableOn_const S.hAfin).integrable_indicator₀ S.hA

private theorem contDiff_mollifiedSetIndicator :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedSetIndicator e A ρ) := by
  rw [mollifiedSetIndicator_eq]
  exact ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed
    S.integrable_indicator_set.locallyIntegrable

private theorem integrable_mollifiedSetIndicator :
    Integrable (mollifiedSetIndicator e A ρ) volume := by
  rw [mollifiedSetIndicator_eq]
  exact ρ.integrable_normed.integrable_convolution _ S.integrable_indicator_set

private theorem mollifiedSetIndicator_mem_Icc (y : (ℝ ∙ e)ᗮ) :
    mollifiedSetIndicator e A ρ y ∈ Icc (0 : ℝ) 1 := by
  rw [mollifiedSetIndicator_apply]
  exact ρ.normed_convolution_indicator_mem_Icc zero_le_one
    S.integrable_indicator_set.locallyIntegrable y

private theorem integral_mollifiedPositiveSectionWeight :
    ∫ y : (ℝ ∙ e)ᗮ, mollifiedPositiveSectionWeight s e ρ y =
      2 * volume.real {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} := by
  simp_rw [mollifiedPositiveSectionWeight_apply]
  rw [integral_convolution (lsmul ℝ ℝ) ρ.integrable_normed
      (integrable_two_mul_indicator_posSection s e S.hD S.hDfin),
    lsmul_apply, ρ.integral_normed, one_smul, integral_indicator₀ S.hD, setIntegral_const,
    smul_eq_mul, mul_comm]

private theorem integral_mollifiedSetIndicator :
    ∫ y : (ℝ ∙ e)ᗮ, mollifiedSetIndicator e A ρ y = volume.real A := by
  simp_rw [mollifiedSetIndicator_apply]
  rw [integral_convolution (lsmul ℝ ℝ) ρ.integrable_normed S.integrable_indicator_set,
    lsmul_apply, ρ.integral_normed, one_smul, integral_indicator₀ S.hA, setIntegral_const,
    smul_eq_mul, mul_one]

private theorem gradW_smooth : ContDiff ℝ (⊤ : ℕ∞) (mollGradW s e ρ) :=
  (InnerProductSpace.toDual ℝ (ℝ ∙ e)ᗮ).symm.toContinuousLinearMap.contDiff.comp
    ((contDiff_mollifiedSectionLength s e ρ S.hv_int.locallyIntegrable).fderiv_right (by simp))

private theorem continuous_norm_fderiv_mollifiedSectionLength :
    Continuous (fun y : (ℝ ∙ e)ᗮ ↦ ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖) :=
  (((contDiff_mollifiedSectionLength s e ρ S.hv_int.locallyIntegrable).of_le
    (by simp)).continuous_fderiv one_ne_zero).norm

private theorem integral_norm_fderiv_mollifiedSectionLength_le :
    ∫ y : (ℝ ∙ e)ᗮ, ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ≤
      (totalVariationOn volume ⊤
        (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s})).toReal := by
  simp_rw [mollifiedSectionLength_eq]
  exact ρ.integral_norm_fderiv_normed_convolution_le S.hv_int.locallyIntegrable S.hv_tv_fin

private theorem contDiff_sqrt_mollified_sq_add_norm_fderiv_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : (ℝ ∙ e)ᗮ ↦
      √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)) := by
  have hs := (contDiff_mollifiedPositiveSectionWeight s e ρ S.hD).sqrt_sq_add_norm_sq_add
    (S.gradW_smooth ρ) (sq_pos_of_pos hδ)
  have heq :
      (fun y : (ℝ ∙ e)ᗮ ↦
        √(mollifiedPositiveSectionWeight s e ρ y ^ 2 + ‖mollGradW s e ρ y‖ ^ 2 + δ ^ 2)) =
      fun y : (ℝ ∙ e)ᗮ ↦
        √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2) :=
    funext fun y ↦ by rw [mollGradW, LinearIsometryEquiv.norm_map]
  rwa [heq] at hs

private theorem continuous_regGradientDensity {δ : ℝ} (hδ : 0 < δ) :
    Continuous (regGradientDensity s e ρ δ) := by
  have hnum : Continuous fun y : (ℝ ∙ e)ᗮ ↦
      mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 :=
    ((contDiff_mollifiedPositiveSectionWeight s e ρ S.hD).continuous.pow 2).add
      ((S.continuous_norm_fderiv_mollifiedSectionLength ρ).pow 2)
  exact hnum.div (S.contDiff_sqrt_mollified_sq_add_norm_fderiv_sq_add_sq ρ hδ).continuous
    fun y ↦ (Real.sqrt_pos.2 (by positivity)).ne'

omit S in
private theorem regGradientDensity_nonneg (δ : ℝ) (y : (ℝ ∙ e)ᗮ) :
    0 ≤ regGradientDensity s e ρ δ y := by
  dsimp only [regGradientDensity]
  positivity

private theorem norm_regGradientDensity_le (δ : ℝ) (y : (ℝ ∙ e)ᗮ) :
    ‖regGradientDensity s e ρ δ y‖ ≤
      mollifiedPositiveSectionWeight s e ρ y + ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ := by
  rw [Real.norm_of_nonneg (regGradientDensity_nonneg ρ δ y)]
  dsimp only [regGradientDensity]
  have hle := Real.div_sqrt_sq_add_sq_add_le
    (mollifiedPositiveSectionWeight s e ρ y)
    ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ (sq_nonneg δ)
  rwa [abs_of_nonneg (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1,
    abs_of_nonneg (opNorm_nonneg _)] at hle

end

/-- Pairing the `2 · 1_D` indicator with the mollification of `η * (d / g)` moves the bump onto
`2 · 1_D` to produce `∫ η * d² / g`. -/
private theorem pair_D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) (η : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    {g : (ℝ ∙ e)ᗮ → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ y, 0 < g y)
    (hψ₀_mem : ∀ y, η y * (mollifiedPositiveSectionWeight s e ρ y / g y) ∈ Icc (0 : ℝ) 1) :
    ∫ y : (ℝ ∙ e)ᗮ,
        {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}.indicator (fun _ ↦ (2 : ℝ)) y *
          (ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
            (fun y ↦ η y * (mollifiedPositiveSectionWeight s e ρ y / g y))) y =
      ∫ y : (ℝ ∙ e)ᗮ, η y * mollifiedPositiveSectionWeight s e ρ y ^ 2 / g y := by
  have hcont : Continuous fun y ↦ η y * (mollifiedPositiveSectionWeight s e ρ y / g y) :=
    η.continuous.mul ((contDiff_mollifiedPositiveSectionWeight s e ρ S.hD).continuous.div hg_cont
      fun y ↦ (hg_pos y).ne')
  rw [ρ.integral_mul_normed_convolution_eq_of_bdd
    (integrable_two_mul_indicator_posSection s e S.hD S.hDfin) hcont.aestronglyMeasurable
    (C := 1) fun y ↦ by rw [Real.norm_of_nonneg (hψ₀_mem y).1]; exact (hψ₀_mem y).2]
  simp_rw [← mollifiedPositiveSectionWeight_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Pairing the `1_A` indicator with the mollification of `d / g` moves the bump onto `1_A` to
produce `∫ a * (d / g)`. -/
private theorem pair_A {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {g : (ℝ ∙ e)ᗮ → ℝ}
    (hdg_cont : Continuous (fun y ↦ mollifiedPositiveSectionWeight s e ρ y / g y))
    (hdg_mem : ∀ y, mollifiedPositiveSectionWeight s e ρ y / g y ∈ Icc (0 : ℝ) 1) :
    ∫ y : (ℝ ∙ e)ᗮ, A.indicator (fun _ ↦ (1 : ℝ)) y *
        (ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
          (fun y ↦ mollifiedPositiveSectionWeight s e ρ y / g y)) y =
      ∫ y : (ℝ ∙ e)ᗮ,
        mollifiedSetIndicator e A ρ y * (mollifiedPositiveSectionWeight s e ρ y / g y) := by
  rw [ρ.integral_mul_normed_convolution_eq_of_bdd S.integrable_indicator_set
    hdg_cont.aestronglyMeasurable
    (C := 1) fun y ↦ by rw [Real.norm_of_nonneg (hdg_mem y).1]; exact (hdg_mem y).2]
  simp_rw [mollifiedSetIndicator_apply]

/-- Pairing `div (ρ ⋆ φ₀)` against `v` moves the mollifier onto `v` and integrates by parts
against `w = ρ ⋆ v`, yielding `∫ η * ‖Dw‖² / g`. -/
private theorem pair_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) (η : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    {g : (ℝ ∙ e)ᗮ → ℝ} (φ₀ : 𝓓(⊤, (ℝ ∙ e)ᗮ))
    (hφ₀_apply : ∀ y, φ₀ y = (-(η y * (g y)⁻¹)) • mollGradW s e ρ y) :
    ∫ y : (ℝ ∙ e)ᗮ,
        divergenceCLM (TestFunction.mollify φ₀ volume ρ (subset_univ _)) y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s} =
      ∫ y : (ℝ ∙ e)ᗮ, η y * ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 / g y := by
  let H := (ℝ ∙ e)ᗮ
  let v : H → ℝ := fun y ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}
  obtain ⟨C, hC⟩ := (divergenceCLM φ₀).continuous.bounded_above_of_compact_support
    (divergenceCLM φ₀).hasCompactSupport
  have h1 : ∫ y : H,
        divergenceCLM (TestFunction.mollify φ₀ volume ρ (subset_univ _)) y * v y =
      ∫ y : H, v y * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (divergenceCLM φ₀ : H → ℝ)) y :=
    integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [mul_comm, divergenceCLM_mollify])
  have h2 : ∀ y : H, mollifiedSectionLength s e ρ y * (divergenceCLM φ₀) y =
      (divergenceCLM φ₀) y • mollifiedSectionLength s e ρ y := fun y ↦ by
    rw [mul_comm, smul_eq_mul]
  rw [h1, ρ.integral_mul_normed_convolution_eq_of_bdd S.hv_int
    (divergenceCLM φ₀).continuous.aestronglyMeasurable hC]
  simp_rw [← mollifiedSectionLength_apply]
  rw [integral_congr_ae (.of_forall h2),
    (((contDiff_mollifiedSectionLength s e ρ S.hv_int.locallyIntegrable).of_le
      (by simp)).contDiffOn.hasWeakFDerivOn_fderiv
      (μ := volume) (Ω := ⊤)).integral_divergenceCLM_smul_eq_neg_integral φ₀,
    ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [(InnerProductSpace.toDual_symm_apply
    (y := fderiv ℝ (mollifiedSectionLength s e ρ) y) (x := φ₀ y)).symm, hφ₀_apply y]
  dsimp only [mollGradW]
  rw [inner_smul_right, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map, div_eq_mul_inv]
  ring

/-- Regularized compactly supported test vector field `φ₀ = -(η / g) • ∇w` on `(ℝ ∙ e)ᗮ`. -/
private def regTestField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ η : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) :
    𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ) :=
  let g : (ℝ ∙ e)ᗮ → ℝ := fun y ↦
    √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
      ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)
  have hg_pos (y : (ℝ ∙ e)ᗮ) : 0 < g y := Real.sqrt_pos.2 (by positivity)
  ⟨fun y ↦ (-(η y * (g y)⁻¹)) • mollGradW s e ρ y,
    ((η.contDiff.mul ((S.contDiff_sqrt_mollified_sq_add_norm_fderiv_sq_add_sq ρ hδ).inv
      fun y ↦ (hg_pos y).ne')).neg).smul (S.gradW_smooth ρ),
    (η.hasCompactSupport.mul_right.neg).smul_right, subset_univ _⟩

private theorem regTestField_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ η : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) (y : (ℝ ∙ e)ᗮ) :
    S.regTestField ρ η hδ y =
      (-(η y * (√(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2))⁻¹)) • mollGradW s e ρ y :=
  rfl

/-- Pointwise quadratic bound `(d/g)² + ‖φ₀‖² ≤ 1` for the regularized test field. -/
private theorem sq_div_add_norm_regTestField_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ η : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) (y : (ℝ ∙ e)ᗮ) :
    let g := √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
      ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)
    (mollifiedPositiveSectionWeight s e ρ y / g) ^ 2 + ‖S.regTestField ρ η hδ y‖ ^ 2 ≤ 1 := by
  intro g
  have hg_pos : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hnorm : ‖S.regTestField ρ η hδ y‖ =
      η y * ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ / g := by
    rw [S.regTestField_apply, norm_smul, norm_neg,
      Real.norm_of_nonneg (mul_nonneg η.nonneg (inv_nonneg.2 hg_pos.le)),
      LinearIsometryEquiv.norm_map, div_eq_mul_inv]
    ring
  rw [hnorm, div_pow, div_pow, mul_pow, ← add_div, div_le_one (sq_pos_of_pos hg_pos),
    Real.sq_sqrt (by positivity)]
  have hη1 : η y ^ 2 ≤ 1 := by nlinarith [η.nonneg (x := y), η.le_one (x := y)]
  nlinarith [sq_nonneg ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖, sq_nonneg δ]

/-- Pointwise norm bound `‖ρ ⋆ φ₀‖ ≤ 1` for the mollified regularized test field. -/
private theorem norm_mollified_field_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ η : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) (y : (ℝ ∙ e)ᗮ) :
    ‖TestFunction.mollify (S.regTestField ρ η hδ) volume ρ (subset_univ _) y‖ ≤ 1 := by
  rw [TestFunction.mollify_apply]
  exact ρ.norm_normed_convolution_le (.of_forall fun z ↦ by
    nlinarith [S.sq_div_add_norm_regTestField_le_one ρ η hδ z,
      sq_nonneg (mollifiedPositiveSectionWeight s e ρ z /
        √(mollifiedPositiveSectionWeight s e ρ z ^ 2 +
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) z‖ ^ 2 + δ ^ 2)),
      norm_nonneg (S.regTestField ρ η hδ z)]) y

/-- Splitting `∫ η * regGradientDensity` into the integrable `d² / g` and `‖Dw‖² / g` parts. -/
private theorem integral_cutoff_mul_regGradientDensity_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ η : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) :
    let g : (ℝ ∙ e)ᗮ → ℝ := fun y ↦
      √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)
    (∫ y : (ℝ ∙ e)ᗮ, η y * regGradientDensity s e ρ δ y) =
      (∫ y : (ℝ ∙ e)ᗮ, η y * mollifiedPositiveSectionWeight s e ρ y ^ 2 / g y) +
        ∫ y : (ℝ ∙ e)ᗮ, η y * ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 / g y := by
  intro g
  let H := (ℝ ∙ e)ᗮ
  have hg_pos (y : H) : 0 < g y := Real.sqrt_pos.2 (by positivity)
  have hg_cont : Continuous g :=
    (S.contDiff_sqrt_mollified_sq_add_norm_fderiv_sq_add_sq ρ hδ).continuous
  have hI1 : Integrable (fun y : H ↦ η y * mollifiedPositiveSectionWeight s e ρ y ^ 2 / g y)
      volume :=
    (integrable_mollifiedPositiveSectionWeight s e ρ S.hD S.hDfin).mono'
      (((η.continuous.mul
          ((contDiff_mollifiedPositiveSectionWeight s e ρ S.hD).continuous.pow 2)).div
        hg_cont fun y ↦ (hg_pos y).ne').aestronglyMeasurable)
      (.of_forall fun y ↦ by
        have hdg := Real.div_sqrt_sq_add_sq_add_sq_mem_Icc
          (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ δ
        have hfac : η y * mollifiedPositiveSectionWeight s e ρ y ^ 2 / g y =
            (η y * (mollifiedPositiveSectionWeight s e ρ y / g y)) *
              mollifiedPositiveSectionWeight s e ρ y := by ring
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg η.nonneg (sq_nonneg _)) (hg_pos y).le),
          hfac]
        exact mul_le_of_le_one_left (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1
          ((mul_le_mul η.le_one hdg.2 hdg.1 zero_le_one).trans_eq (one_mul 1)))
  have hI2 : Integrable
      (fun y : H ↦ η y * ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 / g y) volume :=
    (integrable_norm_fderiv_mollifiedSectionLength s e ρ S.hv_int.locallyIntegrable
        S.hv_tv_fin).mono'
      (((η.continuous.mul ((S.continuous_norm_fderiv_mollifiedSectionLength ρ).pow 2)).div
        hg_cont fun y ↦ (hg_pos y).ne').aestronglyMeasurable)
      (.of_forall fun y ↦ by
        have hfac : η y * ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 / g y =
            (η y * (‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ / g y)) *
              ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ := by ring
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg η.nonneg (sq_nonneg _)) (hg_pos y).le),
          hfac]
        have hle1 : ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ / g y ≤ 1 := by
          simpa only [add_comm (‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2)] using
            (Real.div_sqrt_sq_add_sq_add_sq_mem_Icc
              (opNorm_nonneg (fderiv ℝ (mollifiedSectionLength s e ρ) y))
              (mollifiedPositiveSectionWeight s e ρ y) δ).2
        exact mul_le_of_le_one_left (opNorm_nonneg _)
          ((mul_le_mul η.le_one hle1 (div_nonneg (opNorm_nonneg _) (hg_pos y).le)
            zero_le_one).trans_eq (one_mul 1)))
  rw [← integral_add hI1 hI2]
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
  dsimp only [regGradientDensity, g]
  ring

/-- Bounded-test pairing for the regularized slicing estimate against a compactly supported
cutoff `η` on `(ℝ ∙ e)ᗮ`. -/
private theorem integral_cutoff_mul_div_sqrt_add_two_mul_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (hP : perimeter volume ⊤ s ≠ ∞) {e : E} (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    (S : MollifiedSetup s e A) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    (η : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) :
    let g : (ℝ ∙ e)ᗮ → ℝ := fun y ↦
      √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)
    (∫ y : (ℝ ∙ e)ᗮ, η y * regGradientDensity s e ρ δ y) +
        2 * (∫ y : (ℝ ∙ e)ᗮ,
          mollifiedSetIndicator e A ρ y * (mollifiedPositiveSectionWeight s e ρ y / g y)) ≤
      (perimeter volume ⊤ s).toReal := by
  intro g
  let H := (ℝ ∙ e)ᗮ
  let D : Set H := {y : H | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}
  let κ : H → ℝ := ρ.normed volume
  have hg_pos (y : H) : 0 < g y := Real.sqrt_pos.2 (by positivity)
  have hg_cont : Continuous g :=
    (S.contDiff_sqrt_mollified_sq_add_norm_fderiv_sq_add_sq ρ hδ).continuous
  have hdg_mem (y : H) : mollifiedPositiveSectionWeight s e ρ y / g y ∈ Icc (0 : ℝ) 1 :=
    Real.div_sqrt_sq_add_sq_add_sq_mem_Icc
      (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1
      ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ δ
  let ψ₀ : H → ℝ := fun y ↦ η y * (mollifiedPositiveSectionWeight s e ρ y / g y)
  let φ₀ : 𝓓(⊤, H) := S.regTestField ρ η hδ
  let φ : 𝓓(⊤, H) := TestFunction.mollify φ₀ volume ρ (subset_univ _)
  let ψ : H → ℝ := κ ⋆[lsmul ℝ ℝ, volume] ψ₀
  let α : H → ℝ := κ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ mollifiedPositiveSectionWeight s e ρ y / g y)
  have hdg_cont : Continuous (fun y : H ↦ mollifiedPositiveSectionWeight s e ρ y / g y) :=
    (contDiff_mollifiedPositiveSectionWeight s e ρ S.hD).continuous.div hg_cont
      fun y ↦ (hg_pos y).ne'
  have hψ₀_cont : Continuous ψ₀ := η.continuous.mul hdg_cont
  have hψ₀_mem (y : H) : ψ₀ y ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg η.nonneg (hdg_mem y).1,
      (mul_le_mul η.le_one (hdg_mem y).2 (hdg_mem y).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hsq_α (y : H) : (mollifiedPositiveSectionWeight s e ρ y / g y) ^ 2 + ‖φ₀ y‖ ^ 2 ≤ 1 :=
    S.sq_div_add_norm_regTestField_le_one ρ η hδ y
  have hsq_ψ (y : H) : ψ₀ y ^ 2 + ‖φ₀ y‖ ^ 2 ≤ 1 := by
    have hψle : ψ₀ y ^ 2 ≤ (mollifiedPositiveSectionWeight s e ρ y / g y) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [η.nonneg (x := y), η.le_one (x := y)])
    exact (add_le_add hψle le_rfl).trans (hsq_α y)
  have hφ_le (y : H) : ‖φ y‖ ≤ 1 := S.norm_mollified_field_le_one ρ η hδ y
  have hpair_D := S.pair_D ρ η hg_cont hg_pos hψ₀_mem
  have hpair_A := S.pair_A ρ hdg_cont hdg_mem
  have hpair_div := S.pair_div ρ η φ₀ (S.regTestField_apply ρ η hδ)
  have htermD : ENNReal.ofReal (∫ y : H, D.indicator (fun _ ↦ (2 : ℝ)) y * ψ y) ≤
      2 * ∫⁻ y in D, ENNReal.ofReal √(1 - ‖φ y‖ ^ 2) := by
    simpa only [ENNReal.ofReal_ofNat, φ, ψ, TestFunction.mollify_apply] using
      ρ.ofReal_integral_indicator_mul_convolution_le φ₀.continuous S.hD zero_le_two
        (integrable_two_mul_indicator_posSection s e S.hD S.hDfin) hψ₀_cont hψ₀_mem hsq_ψ
  have htermA : ENNReal.ofReal (2 * ∫ y : H, A.indicator (fun _ ↦ (1 : ℝ)) y * α y) ≤
      2 * ∫⁻ y in A, ENNReal.ofReal √(1 - ‖φ y‖ ^ 2) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    refine mul_le_mul_right ?_ 2
    simpa only [ENNReal.ofReal_one, one_mul, φ, α, TestFunction.mollify_apply] using
      ρ.ofReal_integral_indicator_mul_convolution_le φ₀.continuous S.hA zero_le_one
        S.integrable_indicator_set hdg_cont hdg_mem hsq_α
  rw [S.integral_cutoff_mul_regGradientDensity_eq ρ η hδ]
  refine (ENNReal.ofReal_le_iff_le_toReal hP).1 ?_
  rw [add_right_comm]
  exact (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)).trans <| by
    rw [← hpair_D, ← hpair_A, ← hpair_div]
    exact (add_le_add (add_le_add htermD htermA) le_rfl).trans
      (two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter
        hs hfin e he S.hA hbad φ hφ_le)

/-- Exhausting `(ℝ ∙ e)ᗮ` by radial cutoff bumps in `∫ η_m * regGradientDensity`. -/
private theorem tendsto_integral_cutoff_mul_regGradientDensity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) :
    let ηseq : ℕ → ContDiffBump (0 : (ℝ ∙ e)ᗮ) := fun m ↦
      ⟨(m : ℝ) + 1, (m : ℝ) + 2, by positivity, by linarith⟩
    Tendsto (fun m ↦ ∫ y : (ℝ ∙ e)ᗮ, ηseq m y * regGradientDensity s e ρ δ y)
      atTop (𝓝 (∫ y : (ℝ ∙ e)ᗮ, regGradientDensity s e ρ δ y)) := by
  intro ηseq
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦
      mollifiedPositiveSectionWeight s e ρ y + ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖)
    (fun m ↦ ((ηseq m).continuous.mul
      (S.continuous_regGradientDensity ρ hδ)).aestronglyMeasurable)
    ((integrable_mollifiedPositiveSectionWeight s e ρ S.hD S.hDfin).add
      (integrable_norm_fderiv_mollifiedSectionLength s e ρ S.hv_int.locallyIntegrable S.hv_tv_fin))
    (fun m ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (ηseq m).nonneg (regGradientDensity_nonneg ρ δ y))]
    refine (mul_le_of_le_one_left (regGradientDensity_nonneg ρ δ y) (ηseq m).le_one).trans ?_
    simpa only [Real.norm_of_nonneg (regGradientDensity_nonneg ρ δ y)] using
      S.norm_regGradientDensity_le ρ δ y
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖y‖)] with m hm
    have hball : y ∈ closedBall (0 : (ℝ ∙ e)ᗮ) (ηseq m).rIn := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖y‖ ≤ (m : ℝ) := (Nat.le_ceil ‖y‖).trans (Nat.cast_le.2 hm)
      dsimp only [ηseq]; linarith
    rw [(ηseq m).one_of_mem_closedBall hball, one_mul]

/-- Bound `∫ a * g ≤ Mδ` for the regularized weight `g = √(d² + ‖Dw‖² + δ²)`. -/
private theorem integral_mollifiedSetIndicator_mul_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {e : E} {A : Set (ℝ ∙ e)ᗮ} (S : MollifiedSetup s e A)
    (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) {δ : ℝ} (hδ : 0 < δ) :
    let H := (ℝ ∙ e)ᗮ
    let D : Set H := {y : H | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}
    let v : H → ℝ := fun y ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}
    let Mδ : ℝ := 2 * volume.real D + (totalVariationOn volume ⊤ v).toReal + δ * volume.real A
    let g : H → ℝ := fun y ↦
      √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)
    Integrable (fun y : H ↦ mollifiedSetIndicator e A ρ y * g y) volume ∧
      ∫ y : H, mollifiedSetIndicator e A ρ y * g y ≤ Mδ := by
  intro H D v Mδ g
  have hg_pos (y : H) : 0 < g y := Real.sqrt_pos.2 (by positivity)
  have hle_M : (∫ y : H, mollifiedPositiveSectionWeight s e ρ y) +
      (∫ y : H, ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖) +
      δ * ∫ y : H, mollifiedSetIndicator e A ρ y ≤ Mδ := by
    rw [S.integral_mollifiedPositiveSectionWeight ρ, S.integral_mollifiedSetIndicator ρ]
    dsimp only [Mδ]
    linarith [S.integral_norm_fderiv_mollifiedSectionLength_le ρ]
  have hdg_int : Integrable (fun y : H ↦
      mollifiedPositiveSectionWeight s e ρ y + ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖)
      volume :=
    (integrable_mollifiedPositiveSectionWeight s e ρ S.hD S.hDfin).add
      (integrable_norm_fderiv_mollifiedSectionLength s e ρ S.hv_int.locallyIntegrable S.hv_tv_fin)
  have hag_pt (y : H) :
      mollifiedSetIndicator e A ρ y * g y ≤
        mollifiedPositiveSectionWeight s e ρ y + ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ +
          δ * mollifiedSetIndicator e A ρ y := by
    have hg_le : g y ≤ mollifiedPositiveSectionWeight s e ρ y +
        ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ + δ := by
      simpa only [abs_of_nonneg (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1,
        abs_of_nonneg (opNorm_nonneg _), abs_of_pos hδ]
        using Real.sqrt_sq_add_sq_add_sq_le
          (mollifiedPositiveSectionWeight s e ρ y)
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ δ
    nlinarith [mul_le_mul_of_nonneg_left hg_le (S.mollifiedSetIndicator_mem_Icc ρ y).1,
      (S.mollifiedSetIndicator_mem_Icc ρ y).2,
      (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1,
      opNorm_nonneg (fderiv ℝ (mollifiedSectionLength s e ρ) y)]
  have hag_int : Integrable (fun y : H ↦ mollifiedSetIndicator e A ρ y * g y) volume :=
    (hdg_int.add ((S.integrable_mollifiedSetIndicator ρ).const_mul δ)).mono'
      (((S.contDiff_mollifiedSetIndicator ρ).continuous.mul
        (S.contDiff_sqrt_mollified_sq_add_norm_fderiv_sq_add_sq ρ hδ).continuous)
        |>.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (S.mollifiedSetIndicator_mem_Icc ρ y).1
          (hg_pos y).le)]
        exact hag_pt y)
  refine ⟨hag_int, ?_⟩
  calc ∫ y : H, mollifiedSetIndicator e A ρ y * g y
      ≤ ∫ y : H, (mollifiedPositiveSectionWeight s e ρ y +
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ +
          δ * mollifiedSetIndicator e A ρ y) :=
        integral_mono hag_int (hdg_int.add ((S.integrable_mollifiedSetIndicator ρ).const_mul δ))
          hag_pt
    _ = (∫ y : H, mollifiedPositiveSectionWeight s e ρ y) +
          (∫ y : H, ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖) +
          δ * ∫ y : H, mollifiedSetIndicator e A ρ y := by
        rw [integral_add hdg_int ((S.integrable_mollifiedSetIndicator ρ).const_mul δ),
          integral_add (integrable_mollifiedPositiveSectionWeight s e ρ S.hD S.hDfin)
            (integrable_norm_fderiv_mollifiedSectionLength s e ρ
              S.hv_int.locallyIntegrable S.hv_tv_fin),
          integral_const_mul]
    _ ≤ Mδ := hle_M

/-- Regularized (`δ > 0`) mollified slicing excess inequality, obtained by exhausting `(ℝ ∙ e)ᗮ`
with radial cutoff bumps and applying Cauchy–Schwarz to `∫ a √d`. -/
private theorem mul_integral_reg_add_two_mul_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (hP : perimeter volume ⊤ s ≠ ∞) {e : E} (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    (S : MollifiedSetup s e A) (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ))
    {δ : ℝ} (hδ : 0 < δ) :
    let H := (ℝ ∙ e)ᗮ
    let D : Set H := {y : H | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}
    let v : H → ℝ := fun y ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}
    let Mδ : ℝ := 2 * volume.real D + (totalVariationOn volume ⊤ v).toReal + δ * volume.real A
    Mδ * (∫ y : H, regGradientDensity s e ρ δ y) +
        2 * (∫ y : H,
          mollifiedSetIndicator e A ρ y * √(mollifiedPositiveSectionWeight s e ρ y)) ^ 2 ≤
      Mδ * (perimeter volume ⊤ s).toReal := by
  intro H D v Mδ
  let g : H → ℝ := fun y ↦
    √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
      ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2 + δ ^ 2)
  have hg_pos (y : H) : 0 < g y := Real.sqrt_pos.2 (by positivity)
  let ηseq : ℕ → ContDiffBump (0 : H) := fun m ↦
    ⟨(m : ℝ) + 1, (m : ℝ) + 2, by positivity, by linarith⟩
  have hfull : (∫ y : H, regGradientDensity s e ρ δ y) +
      2 * (∫ y : H,
        mollifiedSetIndicator e A ρ y * (mollifiedPositiveSectionWeight s e ρ y / g y)) ≤
      (perimeter volume ⊤ s).toReal :=
    le_of_tendsto ((S.tendsto_integral_cutoff_mul_regGradientDensity ρ hδ).add tendsto_const_nhds)
      (.of_forall fun m ↦
        S.integral_cutoff_mul_div_sqrt_add_two_mul_le hs hfin hP he hbad ρ (ηseq m) hδ)
  have hadg_int : Integrable
      (fun y : H ↦ mollifiedSetIndicator e A ρ y * (mollifiedPositiveSectionWeight s e ρ y / g y))
      volume :=
    (S.integrable_mollifiedSetIndicator ρ).mul_bdd (c := 1)
      ((contDiff_mollifiedPositiveSectionWeight s e ρ S.hD).continuous.div
        (S.contDiff_sqrt_mollified_sq_add_norm_fderiv_sq_add_sq ρ hδ).continuous
        fun y ↦ (hg_pos y).ne').aestronglyMeasurable
      (.of_forall fun y ↦ by
        have hm := Real.div_sqrt_sq_add_sq_add_sq_mem_Icc
          (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ δ
        rw [Real.norm_of_nonneg hm.1]; exact hm.2)
  obtain ⟨hag_int, hag_le⟩ := S.integral_mollifiedSetIndicator_mul_le ρ hδ
  have hcs := TauCeti.sq_integral_mul_sqrt_le_integral_mul_div_mul
    (.of_forall fun y ↦ (S.mollifiedSetIndicator_mem_Icc ρ y).1)
    (.of_forall fun y ↦ (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1)
    (.of_forall hg_pos) hadg_int hag_int
  have hcs' : (∫ y : H,
      mollifiedSetIndicator e A ρ y * √(mollifiedPositiveSectionWeight s e ρ y)) ^ 2 ≤
      (∫ y : H,
        mollifiedSetIndicator e A ρ y * (mollifiedPositiveSectionWeight s e ρ y / g y)) * Mδ :=
    hcs.trans (mul_le_mul_of_nonneg_left hag_le (integral_nonneg fun y ↦
      mul_nonneg (S.mollifiedSetIndicator_mem_Icc ρ y).1
        (Real.div_sqrt_sq_add_sq_add_sq_mem_Icc
          (mollifiedPositiveSectionWeight_mem_Icc s e ρ S.hD y).1
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ δ).1))
  have hMδ_nonneg : 0 ≤ Mδ := by dsimp [Mδ]; positivity
  nlinarith [mul_le_mul_of_nonneg_left hfull hMδ_nonneg]

end MollifiedSetup

end

end MollifiedExcess

end TauCeti

namespace MeasureTheory.NullMeasurableSet

open TauCeti

/-- Construct the bundled slicing setup from finite volume, finite perimeter, and noninterval
section hypotheses. -/
theorem mkMollifiedSetup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (hP : perimeter volume ⊤ s ≠ ∞) {e : E} (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ} (hA : NullMeasurableSet A volume)
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I) :
    MollifiedSetup s e A :=
  let H := (ℝ ∙ e)ᗮ
  let D : Set H := {y : H | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}
  let v : H → ℝ := fun y ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}
  have hD : NullMeasurableSet D volume :=
    nullMeasurableSet_lt aemeasurable_const (aemeasurable_volume_lineSection e he hs)
  have hDfin : volume D ≠ ∞ := hs.volume_setOf_pos_volume_lineSection_ne_top hfin hP e he
  have hAfin : volume A ≠ ∞ := hs.volume_ne_top_of_noninterval_lineSection hfin hP e he hA hbad
  have hv_tv_fin : totalVariationOn volume ⊤ v ≠ ∞ :=
    ne_top_of_le_ne_top hP (totalVariationOn_measureReal_lineSection_le hs hfin e he)
  have hv_int : Integrable v volume := hs.integrable_measureReal_lineSection hfin e he
  { hD, hA, hDfin, hAfin, hv_tv_fin, hv_int
    hAD := by
      filter_upwards [hbad] with y hy hyA
      by_contra hyD
      exact hy hyA ∅ ordConnected_empty (ae_eq_empty.2 (nonpos_iff_eq_zero.1 (not_lt.1 hyD))) }

/-- **Mollified slicing excess inequality.** Let `s` be a Lebesgue-measurable set of finite volume
and finite perimeter, `e` a unit vector with orthogonal hyperplane `H = (ℝ ∙ e)ᗮ`, `A ⊆ H` a
null-measurable family of noninterval line sections of `s`, and `ρ` a radial smooth bump on `H`.
Writing `D = {y ∈ H | 0 < |s_y|}`, `v(y) = |s_y|`,
`d = mollifiedPositiveSectionWeight s e ρ = ρ ⋆ (2 · 1_D)`,
`w = mollifiedSectionLength s e ρ = ρ ⋆ v`,
`a = mollifiedSetIndicator e A ρ = ρ ⋆ 1_A`, and `M = 2 |D| + |Dv|`, we have

`M ∫ √(d² + ‖Dw‖²) + 2 (∫ a √d)² ≤ M P(s)`. -/
theorem mul_integral_sqrt_sq_add_norm_fderiv_sq_add_two_mul_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (hP : perimeter volume ⊤ s ≠ ∞) (e : E) (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ} (hA : NullMeasurableSet A volume)
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) :
    (2 * volume.real {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} +
        (totalVariationOn volume ⊤
          (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s})).toReal) *
      (∫ y : (ℝ ∙ e)ᗮ,
        √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2)) +
      2 * (∫ y : (ℝ ∙ e)ᗮ,
        mollifiedSetIndicator e A ρ y * √(mollifiedPositiveSectionWeight s e ρ y)) ^ 2 ≤
    (2 * volume.real {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} +
        (totalVariationOn volume ⊤
          (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s})).toReal) *
      (perimeter volume ⊤ s).toReal := by
  let H := (ℝ ∙ e)ᗮ
  let D : Set H := {y : H | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}
  let v : H → ℝ := fun y ↦ volume.real {t : ℝ | (y : E) + t • e ∈ s}
  let M : ℝ := 2 * volume.real D + (totalVariationOn volume ⊤ v).toReal
  have S := hs.mkMollifiedSetup hfin hP he hA hbad
  -- Pass `δ = 1 / (k + 1) → 0⁺` in the regularized estimate by dominated convergence.
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδpos (k : ℕ) : 0 < δseq k := by positivity
  have hδlim : Tendsto δseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM_lim : Tendsto (fun k ↦ M + δseq k * volume.real A) atTop (𝓝 M) := by
    simpa only [zero_mul, add_zero] using (hδlim.mul_const (volume.real A)).const_add M
  have hint_lim : Tendsto
      (fun k ↦ ∫ y : H, regGradientDensity s e ρ (δseq k) y)
      atTop (𝓝 (∫ y : H,
        √(mollifiedPositiveSectionWeight s e ρ y ^ 2 +
          ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦
        mollifiedPositiveSectionWeight s e ρ y + ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖)
      (fun k ↦ (S.continuous_regGradientDensity ρ (hδpos k)).aestronglyMeasurable)
      ((integrable_mollifiedPositiveSectionWeight s e ρ S.hD S.hDfin).add
        (integrable_norm_fderiv_mollifiedSectionLength s e ρ
          S.hv_int.locallyIntegrable S.hv_tv_fin))
      (fun k ↦ .of_forall fun y ↦ S.norm_regGradientDensity_le ρ (δseq k) y)
      (.of_forall fun y ↦ ?_)
    dsimp only [regGradientDensity]
    set x : ℝ :=
      mollifiedPositiveSectionWeight s e ρ y ^ 2 + ‖fderiv ℝ (mollifiedSectionLength s e ρ) y‖ ^ 2
    have hx_nonneg : 0 ≤ x := by positivity
    rcases eq_or_lt_of_le hx_nonneg with hx0 | hxpos
    · simp [← hx0]
    · have hden : Tendsto (fun k ↦ √(x + δseq k ^ 2)) atTop (𝓝 √x) :=
        (Real.continuous_sqrt.tendsto x).comp <| by
          simpa only [zero_pow two_ne_zero, add_zero] using (hδlim.pow 2).const_add x
      have hq := (tendsto_const_nhds (x := x)).div hden (Real.sqrt_pos.2 hxpos).ne'
      rwa [Real.div_sqrt] at hq
  exact le_of_tendsto_of_tendsto ((hM_lim.mul hint_lim).add tendsto_const_nhds)
    (hM_lim.mul_const (perimeter volume ⊤ s).toReal)
    (.of_forall fun k ↦ S.mul_integral_reg_add_two_mul_sq_le hs hfin hP he hbad ρ (hδpos k))

end MeasureTheory.NullMeasurableSet
