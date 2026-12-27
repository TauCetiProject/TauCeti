/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier multipliers with square-integrable symbols

A Fourier multiplier `T_m f = 𝓕⁻ (m • 𝓕 f)` on `L²(E, F)` with a bounded symbol `m` maps `L²` to
`L²`. If the symbol is moreover square integrable, then `m • 𝓕 f` is integrable for every
`f ∈ L²` by the Cauchy–Schwarz inequality, so `T_m f` is the inverse Fourier integral of an
integrable function and hence essentially bounded:

`‖T_m f‖_∞ ≤ ‖m‖₂ ‖f‖₂`

(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`). This is how a multiplier is
shown to differ from another one by an operator from `L²` to `L^∞`: the difference of the symbols
only has to be square integrable.

Both this bound and its `L¹` counterpart for integrable symbols come from the general estimate
`‖T_m f‖_∞ ≤ ‖ψ • 𝓕 f‖₁` whenever `m = ψ` almost everywhere and `ψ • 𝓕 f` is integrable
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_integrable`). It rests on the identity
of `T_m f` with the inverse Fourier integral of `ψ • 𝓕 f`
(`MeasureTheory.Lp.coeFn_fourierMultiplierCLM_of_integrable`). In particular, on a Schwartz
function `s` the multiplier `T_m` is the inverse Fourier integral of `m • 𝓕 s`
(`SchwartzMap.coeFn_fourierMultiplierCLM_toLp_eq_fourierInv`).
-/

public section

noncomputable section

open FourierTransform ENNReal
open scoped SchwartzMap

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **An integrable multiplied transform is an inverse Fourier integral.** If the bounded symbol
`m` agrees almost everywhere with `ψ` and `ψ • 𝓕 f` is integrable, then `T_m f` agrees almost
everywhere with the inverse Fourier integral of `ψ • 𝓕 f`. -/
theorem coeFn_fourierMultiplierCLM_of_integrable {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) {f : Lp F 2 (volume : Measure E)}
    (hg : Integrable (fun ξ ↦ ψ ξ • 𝓕 f ξ) volume) :
    fourierMultiplierCLM F m f =ᵐ[volume] 𝓕⁻ (fun ξ ↦ ψ ξ • 𝓕 f ξ) := by
  set g : E → F := fun ξ ↦ ψ ξ • 𝓕 f ξ
  have hgm : ⇑(m • 𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] g := by
    filter_upwards [coeFn_lpSMul (r := 2) m (𝓕 f), hm] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', h₂]
  have hg₂ : MemLp g 2 volume := (Lp.memLp _).ae_eq hgm
  have hT : fourierMultiplierCLM F m f = 𝓕⁻ (hg₂.toLp g) := by
    rw [fourierMultiplierCLM_apply]
    exact congrArg 𝓕⁻ (Lp.ext (hgm.trans hg₂.coeFn_toLp.symm))
  rw [hT]
  exact hg.coeFn_fourierInv_toLp hg₂

/-- **A Fourier multiplier on a Schwartz function.** On a Schwartz function `s`, the multiplier
`T_m` on `L²` with bounded symbol `m` is the inverse Fourier integral of `m • 𝓕 s`. -/
theorem _root_.SchwartzMap.coeFn_fourierMultiplierCLM_toLp_eq_fourierInv (s : 𝓢(E, F))
    (m : Lp ℂ ∞ (volume : Measure E)) :
    fourierMultiplierCLM F m (s.toLp 2 volume) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (s : E → F) ξ) := by
  have h𝓕 : ⇑(𝓕 (s.toLp 2 volume) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 (s : E → F) := by
    rw [SchwartzMap.toLp_fourier_eq, ← SchwartzMap.fourier_coe]
    exact (𝓕 s).coeFn_toLp two_ne_zero volume
  have hm𝓕 : (fun ξ ↦ m ξ • 𝓕 (s.toLp 2 volume) ξ) =ᵐ[volume]
      fun ξ ↦ m ξ • 𝓕 (s : E → F) ξ := by
    filter_upwards [h𝓕] with ξ hξ
    rw [hξ]
  have hint : Integrable (fun ξ ↦ m ξ • 𝓕 (s : E → F) ξ) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact memLp_one_iff_integrable.1
      ((Lp.memLp m).smul (memLp_one_iff_integrable.2 (𝓕 s).integrable))
  filter_upwards [coeFn_fourierMultiplierCLM_of_integrable (ae_eq_refl m)
    (hint.congr hm𝓕.symm)] with x hx
  rw [hx, Real.fourierInv_congr_ae hm𝓕]

/-- **The `L^∞` bound for an integrable multiplied transform.** If the bounded symbol `m` agrees
almost everywhere with `ψ` and `ψ • 𝓕 f` is integrable, then `T_m f` is the inverse Fourier
integral of `ψ • 𝓕 f`, so `‖T_m f‖_∞ ≤ ‖ψ • 𝓕 f‖₁`. -/
theorem eLpNorm_fourierMultiplierCLM_top_le_of_integrable {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) {f : Lp F 2 (volume : Measure E)}
    (hg : Integrable (fun ξ ↦ ψ ξ • 𝓕 f ξ) volume) :
    eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm (fun ξ ↦ ψ ξ • 𝓕 f ξ) 1 volume := by
  set g : E → F := fun ξ ↦ ψ ξ • 𝓕 f ξ
  have hTg : ⇑(fourierMultiplierCLM F m f) =ᵐ[volume] 𝓕 g ∘ Neg.neg := by
    filter_upwards [coeFn_fourierMultiplierCLM_of_integrable hm hg] with x hx
    rw [hx, Real.fourierInv_eq_fourier_neg, Function.comp_apply]
  calc eLpNorm (fourierMultiplierCLM F m f) ∞ volume = eLpNorm (𝓕 g) ∞ volume := by
        rw [eLpNorm_congr_ae hTg, eLpNorm_comp_measurePreserving
          hg.continuous_fourier.aestronglyMeasurable (Measure.measurePreserving_neg volume)]
    _ ≤ eLpNorm g 1 volume := TauCeti.eLpNorm_fourier_top_le g

/-- **The `L² → L^∞` bound for a square-integrable symbol.** If the bounded symbol `m` agrees
almost everywhere with a square-integrable `ψ`, then `‖T_m f‖_∞ ≤ ‖ψ‖₂ ‖f‖₂` for every `f ∈ L²`. -/
theorem eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) (hψ : MemLp ψ 2 volume) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm ψ 2 volume * eLpNorm f 2 volume :=
  calc eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm (fun ξ ↦ ψ ξ • 𝓕 f ξ) 1 volume :=
        eLpNorm_fourierMultiplierCLM_top_le_of_integrable hm
          (memLp_one_iff_integrable.1 (hψ.smul (r := 1) (Lp.memLp (𝓕 f))))
    _ ≤ eLpNorm ψ 2 volume * eLpNorm (⇑(𝓕 f : Lp F 2 (volume : Measure E))) 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm hψ.aestronglyMeasurable (Lp.aestronglyMeasurable _)
    _ = eLpNorm ψ 2 volume * eLpNorm f 2 volume := by rw [Lp.eLpNorm_fourier_eq, Lp.eNorm_def]

end MeasureTheory.Lp
