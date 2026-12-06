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
-/

public section

noncomputable section

open FourierTransform ENNReal

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The `L² → L^∞` bound for a square-integrable symbol.** If the bounded symbol `m` agrees
almost everywhere with a square-integrable `ψ`, then `‖T_m f‖_∞ ≤ ‖ψ‖₂ ‖f‖₂` for every `f ∈ L²`. -/
theorem eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) (hψ : MemLp ψ 2 volume) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm ψ 2 volume * eLpNorm f 2 volume := by
  set g : E → F := fun ξ ↦ ψ ξ • 𝓕 f ξ
  have hg₁ : MemLp g 1 volume := hψ.smul (r := 1) (Lp.memLp (𝓕 f))
  have hgm : ⇑(m • 𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] g := by
    filter_upwards [coeFn_lpSMul (r := 2) m (𝓕 f), hm] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', h₂]
  have hg₂ : MemLp g 2 volume := (Lp.memLp _).ae_eq hgm
  have hT : fourierMultiplierCLM F m f = 𝓕⁻ (hg₂.toLp g) := by
    rw [fourierMultiplierCLM_apply]
    exact congrArg 𝓕⁻ (Lp.ext (hgm.trans hg₂.coeFn_toLp.symm))
  -- `T_m f` is the inverse Fourier integral of the integrable function `g`.
  have hgi : Integrable g volume := memLp_one_iff_integrable.1 hg₁
  have hbound : ∀ᵐ x ∂volume, ‖fourierMultiplierCLM F m f x‖ ≤ ∫ ξ, ‖g ξ‖ := by
    rw [hT]
    filter_upwards [hgi.coeFn_fourierInv_toLp hg₂] with x hx
    rw [hx, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm g (-x)
  have hf : eLpNorm (⇑(𝓕 f : Lp F 2 (volume : Measure E))) 2 volume = eLpNorm f 2 volume :=
    (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1
      (by simpa only [Lp.norm_def] using Lp.norm_fourier_eq f)
  calc eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ ENNReal.ofReal (∫ ξ, ‖g ξ‖) := by
        rw [eLpNorm_exponent_top]
        · exact eLpNormEssSup_le_of_ae_bound hbound
        · exact Lp.aestronglyMeasurable _
    _ = eLpNorm g 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hgi.aestronglyMeasurable,
          ofReal_integral_norm_eq_lintegral_eNorm hgi]
    _ ≤ eLpNorm ψ 2 volume * eLpNorm (⇑(𝓕 f : Lp F 2 (volume : Measure E))) 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm hψ.aestronglyMeasurable (Lp.aestronglyMeasurable _)
    _ = eLpNorm ψ 2 volume * eLpNorm f 2 volume := by rw [hf]

end MeasureTheory.Lp
