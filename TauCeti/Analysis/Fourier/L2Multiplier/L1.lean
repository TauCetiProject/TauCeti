/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.MeasureTheory.Function.Lp.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Multipliers with Schwartz symbols from `L¹` to `L^∞`

Let `E` be a finite-dimensional real inner product space and `σ` a Schwartz symbol on `E`. The
`L²` Fourier multiplier `T_σ f = 𝓕⁻ (σ • 𝓕 f)` is convolution with the Schwartz kernel `𝓕⁻ σ`
(`SchwartzMap.coeFn_fourierMultiplierCLM_toLp`). The kernel is bounded, so the same convolution
is defined on every integrable function, and this file packages it as the bounded operator

`SchwartzMap.fourierMultiplierL1 F σ : L¹(E, F) →L[ℂ] L^∞(E, F)`, `f ↦ (x ↦ ∫ 𝓕⁻ σ (x - y) • f y)`,

whose norm is at most any bound `B` on `|𝓕⁻ σ|` (`SchwartzMap.norm_fourierMultiplierL1_le`). It is
the extension of `T_σ` to `L¹`:

* on functions in `L¹ ∩ L²` it agrees almost everywhere with the `L²` multiplier
  (`SchwartzMap.fourierMultiplierL1_ae_eq_fourierMultiplierCLM`);
* on every `f ∈ L¹` it agrees with Mathlib's multiplier `TemperedDistribution.fourierMultiplierCLM`
  on tempered distributions: the tempered distribution `σ(D) f` is the essentially bounded
  function `SchwartzMap.fourierMultiplierL1 F σ f`
  (`SchwartzMap.toTemperedDistribution_fourierMultiplierL1`).

This is the form in which the dispersive estimates for frequency-localized propagators, whose
localized symbols are Schwartz functions, hold on all of `L¹` rather than only on `L¹ ∩ L²`.

## The argument

The operator is Young's convolution operator `ContinuousLinearMap.convolutionLpL` for the
exponents `∞`, `1`, `∞`, applied to the class of `𝓕⁻ σ` in `L^∞`. Agreement with the `L²`
multiplier is the kernel representation of the latter. The two maps `L¹ → 𝓢'`, `f ↦ σ(D) f` and
`f ↦ 𝓕⁻ σ ⋆ f`, are continuous and agree on Schwartz functions, which lie in `L¹ ∩ L²`, by the
agreement of the `L²` multiplier with Mathlib's multiplier
(`MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq`); Schwartz functions are dense
in `L¹` (`SchwartzMap.denseRange_toLpCLM`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 2.5 (convolution operators and
  multipliers).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The **Fourier multiplier with Schwartz symbol `σ` from `L¹` to `L^∞`**: convolution with the
Schwartz kernel `𝓕⁻ σ`, `f ↦ (x ↦ ∫ 𝓕⁻ σ (x - y) • f y)`. It is the Young operator
`ContinuousLinearMap.convolutionLpL` for the exponents `r = ∞`, `p = 1`, `q = ∞`, applied to the
class of `𝓕⁻ σ` in `L^∞`. For complete `F` it is the multiplier `σ(D)` on integrable functions
(`SchwartzMap.fourierMultiplierL1_ae_eq_fourierMultiplierCLM`,
`SchwartzMap.toTemperedDistribution_fourierMultiplierL1`). For incomplete `F`, where every Bochner
integral vanishes, it is zero. -/
def fourierMultiplierL1 (σ : 𝓢(E, ℂ)) :
    Lp F 1 (volume : Measure E) →L[ℂ] Lp F ∞ (volume : Measure E) :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).convolutionLpL volume
    (by simp : (∞⁻¹ + 1⁻¹ : ℝ≥0∞) = 1 + ∞⁻¹) ((𝓕⁻ σ).toLp ∞)

/-- `σ(D) f` is the convolution `x ↦ ∫ 𝓕⁻ σ (x - y) • f y` almost everywhere. -/
theorem coeFn_fourierMultiplierL1 (σ : 𝓢(E, ℂ)) (f : Lp F 1 (volume : Measure E)) :
    σ.fourierMultiplierL1 F f =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ σ (x - y) • f y := by
  refine (ContinuousLinearMap.coeFn_convolutionLpL _ _ _ f).trans (.of_forall fun x ↦ ?_)
  rw [convolution_congr _ ((𝓕⁻ σ).coeFn_toLp ∞) .rfl, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply]

/-- **The `L¹ → L^∞` bound**: if the kernel `𝓕⁻ σ` is bounded by `B`, then `σ(D)` has norm at most
`B` from `L¹` to `L^∞`. -/
theorem norm_fourierMultiplierL1_le (σ : 𝓢(E, ℂ)) {B : ℝ} (hB : ∀ x, ‖𝓕⁻ σ x‖ ≤ B) :
    ‖σ.fourierMultiplierL1 F‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun f ↦
    (ContinuousLinearMap.norm_convolutionLpL_apply_apply_le _ _ _ f).trans ?_
  gcongr
  refine (mul_le_mul ContinuousLinearMap.opNorm_lsmul_le
    (Lp.norm_le_of_ae_bound_top hB0 ?_) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  filter_upwards [(𝓕⁻ σ).coeFn_toLp ∞] with x hx
  rw [hx]
  exact hB x

end NormedSpace

/-! ### Agreement with the multiplier on `L²` and on tempered distributions -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Agreement with the `L²` multiplier.** On a function lying both in `L¹` and in `L²`, the
multiplier with Schwartz symbol `σ` from `L¹` to `L^∞` agrees almost everywhere with the `L²`
multiplier `MeasureTheory.Lp.fourierMultiplierCLM` with the same symbol. -/
theorem fourierMultiplierL1_ae_eq_fourierMultiplierCLM (σ : 𝓢(E, ℂ))
    {f : Lp F 1 (volume : Measure E)} {g : Lp F 2 (volume : Measure E)} (hfg : f =ᵐ[volume] g) :
    σ.fourierMultiplierL1 F f =ᵐ[volume] Lp.fourierMultiplierCLM F (σ.toLp ∞) g := by
  filter_upwards [σ.coeFn_fourierMultiplierL1 f, σ.coeFn_fourierMultiplierCLM_toLp g]
    with x h₁ h₂
  rw [h₁, h₂]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by simp only [hy])

/-- **The multiplier of an integrable function.** For a Schwartz symbol `σ` and `f ∈ L¹(E, F)`,
the tempered distribution `σ(D) f` (`TemperedDistribution.fourierMultiplierCLM`) is the essentially
bounded function `SchwartzMap.fourierMultiplierL1 F σ f`, the convolution of `f` with `𝓕⁻ σ`. -/
theorem toTemperedDistribution_fourierMultiplierL1 (σ : 𝓢(E, ℂ))
    (f : Lp F 1 (volume : Measure E)) :
    (σ.fourierMultiplierL1 F f : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F (σ : E → ℂ) (f : 𝓢'(E, F)) := by
  -- Both sides are continuous in `f ∈ L¹`, and Schwartz functions are dense in `L¹`.
  have hdense := SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 1) (μ := volume)
    ENNReal.one_ne_top
  refine congrFun (hdense.equalizer
    ((Lp.toTemperedDistributionCLM F volume ∞).continuous.comp
      (σ.fourierMultiplierL1 F).continuous)
    ((TemperedDistribution.fourierMultiplierCLM F (σ : E → ℂ)).continuous.comp
      (Lp.toTemperedDistributionCLM F volume 1).continuous) ?_) f
  -- On a Schwartz function `φ`, both sides are the `L²` multiplier of `φ`.
  funext φ
  have h₁₂ : (φ.toLp 1 : E → F) =ᵐ[volume] φ.toLp 2 :=
    (φ.coeFn_toLp 1 volume).trans (φ.coeFn_toLp 2 volume).symm
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, Lp.toTemperedDistributionCLM_apply]
  rw [Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 h₁₂,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ σ.hasTemperateGrowth (σ.memLp ∞),
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  exact σ.fourierMultiplierL1_ae_eq_fourierMultiplierCLM h₁₂

end InnerProductSpace

end SchwartzMap
