/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Group.Convolution.SMul
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Stationary measures of an action

Let `G` act on a measurable space `X` with measurable action map, and let `μ` be a measure on `G`.
A measure `ν` on `X` is `μ`-stationary if its convolution with `μ` along the action is `ν` again,
`μ.smulConv ν = ν`. For probability measures this says that `g • x` has the law `ν` of `x` when `g`
has law `μ` and is independent of `x`. Equivalently, `ν` is invariant for the kernel
`μ.smulKernel`, the transition kernel of the random walk on `X` with steps of law `μ`; invariance
under the single elements of `G` is not required.

The `n`-step kernel of this random walk is the kernel of the `n`-th convolution power of `μ`, so
that a `μ`-stationary measure is stationary for every convolution power of `μ`.

Every result has an additive form, for an additive action.

## Main definitions

* `MeasureTheory.Measure.IsSMulStationary μ ν`: the measure `ν` is `μ`-stationary.

## Main results

* `MeasureTheory.Measure.isSMulStationary_iff_forall_apply`,
  `MeasureTheory.Measure.isSMulStationary_iff_forall_lintegral`,
  `MeasureTheory.Measure.isSMulStationary_iff_forall_integral`: stationarity in terms of the masses
  of measurable sets and lower integrals for s-finite `ν`, and of integrals of bounded measurable
  functions for finite `ν`.
* `MeasureTheory.Measure.isSMulStationary_iff_invariant`: for s-finite `μ` and `ν`, stationarity
  is invariance under the kernel `μ.smulKernel`.
* `MeasureTheory.Measure.isSMulStationary_of_ae_map_eq`: an s-finite measure invariant under
  `μ`-almost every element of `G` is stationary for the probability measure `μ`.
* `MeasureTheory.Measure.isSMulStationary_dirac_one`,
  `MeasureTheory.Measure.isSMulStationary_zero`: every s-finite measure is stationary for the point
  mass at `1`, and the zero measure is stationary for every `μ`.
* `MeasureTheory.Measure.IsSMulStationary.add`, `MeasureTheory.Measure.IsSMulStationary.smul`: the
  stationary measures are closed under sums and scalar multiples.
* `MeasureTheory.Measure.IsSMulStationary.map`: images under equivariant maps are stationary.
* `MeasureTheory.Measure.isSMulStationary_map_left_iff`: stationarity when the acting variable is
  read in another set, for example in a monoid containing the given one.
* `MeasureTheory.Measure.IsSMulStationary.mconv`,
  `MeasureTheory.Measure.IsSMulStationary.mconvolutionPower`: stationarity for convolutions
  with s-finite right factor and for powers of s-finite measures.
* `MeasureTheory.Measure.smulKernel_mconvolutionPower`,
  `MeasureTheory.Measure.vaddKernel_convolutionPower`: the kernel of the `n`-th convolution
  power of `μ` is the `n`-th power of the kernel of `μ`.

## References

* Y. Benoist and J.-F. Quint, *Random Walks on Reductive Groups*, Ergebnisse der Mathematik 62,
  Springer, 2016, §2.4.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G H X Y : Type*} [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace X]
  [MeasurableSpace Y]

section SMul

variable [SMul G X] {μ : Measure G} {ν ν₁ ν₂ : Measure X}

/-- A measure `ν` on `X` is stationary for a measure `μ` on `G` if the convolution of `μ` and `ν`
along the action of `G` on `X` is `ν`. -/
@[to_additive /-- A measure `ν` on `X` is stationary for a measure `μ` on `G` if the convolution of
  `μ` and `ν` along the additive action of `G` on `X` is `ν`. -/]
def IsSMulStationary (μ : Measure G) (ν : Measure X) : Prop :=
  μ.smulConv ν = ν

/-- Stationarity is the equation `μ.smulConv ν = ν`. -/
@[to_additive /-- Stationarity is the equation `μ.vaddConv ν = ν`. -/]
theorem isSMulStationary_def : μ.IsSMulStationary ν ↔ μ.smulConv ν = ν :=
  Iff.rfl

/-- The convolution of `μ` with a `μ`-stationary measure `ν` is `ν`. -/
@[to_additive /-- The convolution of `μ` with a `μ`-stationary measure `ν` is `ν`. -/]
theorem IsSMulStationary.smulConv_eq (h : μ.IsSMulStationary ν) : μ.smulConv ν = ν :=
  isSMulStationary_def.1 h

/-- A stationary measure is s-finite, since the convolution with any other measure is zero. -/
@[to_additive /-- A stationary measure is s-finite, since the convolution with any other measure is
  zero. -/]
theorem IsSMulStationary.sfinite (h : μ.IsSMulStationary ν) : SFinite ν := by
  by_contra hν
  exact hν (h.smulConv_eq ▸ smulConv_eq_zero_of_not_sfinite μ hν ▸ inferInstance)

/-- The zero measure is stationary for every measure on `G`. -/
@[to_additive (attr := simp) /-- The zero measure is stationary for every measure on `G`. -/]
theorem isSMulStationary_zero (μ : Measure G) : μ.IsSMulStationary (0 : Measure X) :=
  isSMulStationary_def.2 (smulConv_zero μ)

variable [MeasurableSMul₂ G X]

/-- A scalar multiple of a stationary measure is stationary. -/
@[to_additive IsVAddStationary.smul /-- A scalar multiple of a stationary measure is stationary. -/]
theorem IsSMulStationary.smul (h : μ.IsSMulStationary ν) (c : ℝ≥0∞) :
    μ.IsSMulStationary (c • ν) := by
  rw [isSMulStationary_def, smulConv_smul_right, h.smulConv_eq]

/-- The sum of two stationary measures is stationary. -/
@[to_additive /-- The sum of two stationary measures is stationary. -/]
theorem IsSMulStationary.add (h₁ : μ.IsSMulStationary ν₁) (h₂ : μ.IsSMulStationary ν₂) :
    μ.IsSMulStationary (ν₁ + ν₂) := by
  have := h₁.sfinite
  have := h₂.sfinite
  rw [isSMulStationary_def, smulConv_add, h₁.smulConv_eq, h₂.smulConv_eq]

/-- An s-finite measure `ν` is `μ`-stationary if and only if `∫⁻ g, ν {x | g • x ∈ s} ∂μ = ν s` for
every measurable set `s`. -/
@[to_additive /-- An s-finite measure `ν` is `μ`-stationary if and only if
  `∫⁻ g, ν {x | g +ᵥ x ∈ s} ∂μ = ν s` for every measurable set `s`. -/]
theorem isSMulStationary_iff_forall_apply [SFinite ν] :
    μ.IsSMulStationary ν ↔
      ∀ s, MeasurableSet s → ∫⁻ g, ν {x | g • x ∈ s} ∂μ = ν s := by
  rw [isSMulStationary_def, Measure.ext_iff]
  exact forall₂_congr fun s hs ↦ by rw [smulConv_apply μ ν hs]

/-- An s-finite measure `ν` is `μ`-stationary if and only if
`∫⁻ g, ∫⁻ x, f (g • x) ∂ν ∂μ = ∫⁻ x, f x ∂ν` for every measurable `f` with values in `[0, ∞]`. -/
@[to_additive /-- An s-finite measure `ν` is `μ`-stationary if and only if
  `∫⁻ g, ∫⁻ x, f (g +ᵥ x) ∂ν ∂μ = ∫⁻ x, f x ∂ν` for every measurable `f` with values in
  `[0, ∞]`. -/]
theorem isSMulStationary_iff_forall_lintegral [SFinite ν] :
    μ.IsSMulStationary ν ↔
      ∀ f : X → ℝ≥0∞, Measurable f → ∫⁻ g, ∫⁻ x, f (g • x) ∂ν ∂μ = ∫⁻ x, f x ∂ν := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ext_of_lintegral _ fun f hf ↦ ?_⟩
  · rw [← lintegral_smulConv hf.aemeasurable, h.smulConv_eq]
  · rw [lintegral_smulConv hf.aemeasurable, h f hf]

omit [SMul G X] [MeasurableSMul₂ G X] in
private lemma eq_zero_of_infinite_mass_mul_real [IsFiniteMeasure ν] (hμ : ¬ IsFiniteMeasure μ)
    (h : μ.real Set.univ * ν.real Set.univ = ν.real Set.univ) : ν = 0 := by
  have hμ' : μ.real Set.univ = 0 := by
    rw [measureReal_def, not_isFiniteMeasure_iff.1 hμ, ENNReal.toReal_top]
  rw [hμ', zero_mul] at h
  exact measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top ν _)).1 h.symm)

/-- A finite measure `ν` is `μ`-stationary if and only if
`∫ g, ∫ x, f (g • x) ∂ν ∂μ = ∫ x, f x ∂ν` for every bounded measurable real function `f`. -/
@[to_additive /-- A finite measure `ν` is `μ`-stationary if and only if
  `∫ g, ∫ x, f (g +ᵥ x) ∂ν ∂μ = ∫ x, f x ∂ν` for every bounded measurable real function `f`. -/]
theorem isSMulStationary_iff_forall_integral [IsFiniteMeasure ν] :
    μ.IsSMulStationary ν ↔ ∀ f : X → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      ∫ g, ∫ x, f (g • x) ∂ν ∂μ = ∫ x, f x ∂ν := by
  have hint [IsFiniteMeasure (μ.smulConv ν)] {f : X → ℝ} (hf : Measurable f)
      (hC : ∃ C, ∀ x, ‖f x‖ ≤ C) : ∫ x, f x ∂μ.smulConv ν = ∫ g, ∫ x, f (g • x) ∂ν ∂μ :=
    let ⟨C, hC⟩ := hC
    integral_smulConv (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC))
  refine ⟨fun h f hf hC ↦ ?_, fun h ↦ ?_⟩
  · have : IsFiniteMeasure (μ.smulConv ν) := by rwa [h.smulConv_eq]
    rw [← hint hf hC, h.smulConv_eq]
  by_cases hμ : IsFiniteMeasure μ
  · ext s hs
    have hf : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator hs
    have hC : ∃ C, ∀ x, ‖s.indicator (1 : X → ℝ) x‖ ≤ C :=
      ⟨1, fun x ↦ (norm_indicator_le_norm_self _ x).trans norm_one.le⟩
    rw [← measureReal_eq_measureReal_iff, ← integral_indicator_one hs, ← integral_indicator_one hs,
      hint hf hC, h _ hf hC]
  · -- If `μ` is infinite, the equation for `f = 1` says that `ν` has total mass zero.
    have h1 := h (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ norm_one.le⟩
    rw [eq_zero_of_infinite_mass_mul_real hμ (ν := ν) (by
      simpa only [integral_const, smul_eq_mul, mul_one] using h1)]
    exact isSMulStationary_zero μ

/-- A finite measure is stationary exactly when averaging a bounded measurable real function
over the acting measure before integrating over the state preserves its integral. -/
@[to_additive /-- A finite measure is stationary exactly when averaging a bounded measurable real
  function over the additive acting measure before integrating over the state preserves its
  integral. -/]
theorem isSMulStationary_iff_forall_integral_symm [IsFiniteMeasure ν] :
    μ.IsSMulStationary ν ↔ ∀ f : X → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      ∫ x, ∫ g, f (g • x) ∂μ ∂ν = ∫ x, f x ∂ν := by
  rw [isSMulStationary_iff_forall_integral]
  by_cases hμ : IsFiniteMeasure μ
  · refine forall_congr' fun f ↦ forall_congr' fun hf ↦ forall_congr' fun ⟨C, hC⟩ ↦ ?_
    have hi : Integrable f (μ.smulConv ν) :=
      .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    rw [← integral_smulConv hi, ← integral_smulConv_symm hi]
  constructor <;> intro h
  all_goals
    have h1 := h (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ norm_one.le⟩
    have hν : ν = 0 := eq_zero_of_infinite_mass_mul_real hμ (by
      simpa only [integral_const, smul_eq_mul, one_mul, mul_comm] using h1)
    simp [hν]

/-- For s-finite `μ` and `ν`, stationarity of `ν` for `μ` is equivalent to invariance under
the kernel `x ↦ μ.map (· • x)`. -/
@[to_additive /-- For s-finite `μ` and `ν`, stationarity of `ν` for `μ` is equivalent to invariance
  under the kernel `x ↦ μ.map (· +ᵥ x)`. -/]
theorem isSMulStationary_iff_invariant [SFinite μ] [SFinite ν] :
    μ.IsSMulStationary ν ↔ μ.smulKernel.Invariant ν := by
  rw [isSMulStationary_def, Kernel.Invariant, bind_smulKernel]

/-- An s-finite measure invariant under almost every element of `G` for a probability measure `μ` is
`μ`-stationary. -/
@[to_additive /-- An s-finite measure invariant under almost every element of `G` for a probability
  measure `μ` is `μ`-stationary. -/]
theorem isSMulStationary_of_ae_map_eq [IsProbabilityMeasure μ] [SFinite ν]
    (h : ∀ᵐ g ∂μ, ν.map (g • ·) = ν) : μ.IsSMulStationary ν := by
  refine isSMulStationary_iff_forall_apply.2 fun s hs ↦ ?_
  have hs' : ∀ᵐ g ∂μ, ν {x | g • x ∈ s} = ν s := h.mono fun g hg ↦
    (map_apply (measurable_const_smul g) hs).symm.trans (congrArg (· s) hg)
  rw [lintegral_congr_ae hs', lintegral_const, measure_univ, mul_one]

/-- The image of a `μ`-stationary measure under an almost everywhere equivariant map is
`μ`-stationary. -/
@[to_additive /-- The image of a `μ`-stationary measure under an almost everywhere equivariant map
  is `μ`-stationary. -/]
theorem IsSMulStationary.map [SMul G Y] [MeasurableSMul₂ G Y] (h : μ.IsSMulStationary ν)
    {φ : X → Y} (hφ : AEMeasurable φ ν) (hsmul : ∀ᵐ p ∂μ.prod ν, φ (p.1 • p.2) = p.1 • φ p.2) :
    μ.IsSMulStationary (ν.map φ) := by
  have := h.sfinite
  rw [isSMulStationary_def, ← map_smulConv_of_equivariant hφ (h.smulConv_eq.symm ▸ hφ) hsmul,
    h.smulConv_eq]

omit [MeasurableSMul₂ G X] in
/-- If `f g` and `g` act in the same way almost everywhere, then `ν` is stationary for the image of
`μ` under `f` if and only if it is `μ`-stationary. For the inclusion `f` of a submonoid this says
that stationarity can be read on the submonoid or on the monoid. -/
@[to_additive /-- If `f g` and `g` act in the same way almost everywhere, then `ν` is stationary for
  the image of `μ` under `f` if and only if it is `μ`-stationary. For the inclusion `f` of an
  additive submonoid this says that stationarity can be read on the submonoid or on the
  monoid. -/]
theorem isSMulStationary_map_left_iff [SMul H X] [MeasurableSMul₂ H X] {f : G → H}
    (hf : AEMeasurable f μ) (h : ∀ᵐ p ∂μ.prod ν, f p.1 • p.2 = p.1 • p.2) :
    (μ.map f).IsSMulStationary ν ↔ μ.IsSMulStationary ν := by
  rw [isSMulStationary_def, isSMulStationary_def, map_left_smulConv hf h]

end SMul

section Monoid

variable [Monoid G] {ν : Measure X}

/-- Every s-finite measure is stationary for the point mass at `1`. -/
@[to_additive (attr := simp) /-- Every s-finite measure is stationary for the point mass at
  `0`. -/]
theorem isSMulStationary_dirac_one [MulAction G X] [MeasurableSMul₂ G X]
    (ν : Measure X) [SFinite ν] :
    (dirac (1 : G)).IsSMulStationary ν :=
  isSMulStationary_def.2 (dirac_one_smulConv ν)

variable [MeasurableMul₂ G]

section

variable [SemigroupAction G X] [MeasurableSMul₂ G X]

/-- For s-finite `μ₂`, stationarity for both `μ₁` and `μ₂` implies stationarity for `μ₁ ∗ₘ μ₂`. -/
@[to_additive
  /-- For s-finite `μ₂`, stationarity for both `μ₁` and `μ₂` implies stationarity for `μ₁ ∗ μ₂`. -/]
theorem IsSMulStationary.mconv {μ₁ μ₂ : Measure G} [SFinite μ₂] (h₁ : μ₁.IsSMulStationary ν)
    (h₂ : μ₂.IsSMulStationary ν) : (μ₁ ∗ₘ μ₂).IsSMulStationary ν := by
  rw [isSMulStationary_def, smulConv_assoc, h₂.smulConv_eq, h₁.smulConv_eq]

/-- For s-finite `μ`, every `μ`-stationary measure is stationary for every
convolution power of `μ`. -/
@[to_additive convolutionPower
  /-- For s-finite `μ`, every `μ`-stationary measure is stationary for every
  convolution power of `μ`. -/]
theorem IsSMulStationary.mconvolutionPower {μ : Measure G} [SFinite μ] (h : μ.IsSMulStationary ν)
    (n : ℕ) : (μ.mconvolutionPower n).IsSMulStationary ν := by
  induction n with
  | zero =>
    rw [mconvolutionPower_zero, isSMulStationary_def, ← h.smulConv_eq, ← smulConv_assoc,
      dirac_one_mconv]
  | succ n ih => simpa only [mconvolutionPower_succ] using ih.mconv h

end

variable [MulAction G X] [MeasurableSMul₂ G X]

/-- For s-finite `μ`, the kernel of its `n`-th convolution power is the `n`-th power of its kernel.
When `μ` is a probability measure, the random walk with step law `μ` started at `x` has law
`(μ.mconvolutionPower n).map (· • x)` at time `n`. -/
theorem smulKernel_mconvolutionPower (μ : Measure G) [SFinite μ] (n : ℕ) :
    ((μ.mconvolutionPower n).smulKernel : Kernel X X) = μ.smulKernel ^ n := by
  induction n with
  | zero => simp only [mconvolutionPower_zero, smulKernel_dirac_one, pow_zero, Kernel.one_def]
  | succ n ih => simp only [mconvolutionPower_succ, smulKernel_mconv, ih, pow_succ, Kernel.mul_def]

end Monoid

section AddMonoid

variable [AddMonoid G] [AddAction G X] [MeasurableVAdd₂ G X] [MeasurableAdd₂ G]

-- Not generated by `to_additive`, which would also translate the power of the kernel on the right.
/-- For s-finite `μ`, the kernel of its `n`-th convolution power is the `n`-th power of its kernel.
When `μ` is a probability measure, the random walk with step law `μ` started at `x` has law
`(μ.convolutionPower n).map (· +ᵥ x)` at time `n`. -/
theorem vaddKernel_convolutionPower (μ : Measure G) [SFinite μ] (n : ℕ) :
    ((μ.convolutionPower n).vaddKernel : Kernel X X) = μ.vaddKernel ^ n := by
  induction n with
  | zero => simp only [convolutionPower_zero, vaddKernel_dirac_zero, pow_zero, Kernel.one_def]
  | succ n ih => simp only [convolutionPower_succ, vaddKernel_conv, ih, pow_succ, Kernel.mul_def]

end AddMonoid

end MeasureTheory.Measure
