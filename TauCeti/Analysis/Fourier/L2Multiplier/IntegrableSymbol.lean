/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier multipliers with integrable symbols

A Fourier multiplier `T_m f = 𝓕⁻ (m • 𝓕 f)` on `L²(E, F)` with a bounded symbol `m` maps `L²` to
`L²`. If the symbol is moreover integrable and `f ∈ L¹ ∩ L²`, then `𝓕 f` is the Fourier integral
of `f`, bounded by `‖f‖₁`, so `m • 𝓕 f` is integrable and `T_m f` is the inverse Fourier integral
of an integrable function. Hence `T_m f` is essentially bounded:

`‖T_m f‖_∞ ≤ ‖m‖₁ ‖f‖₁`

(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one`). It is the `L¹` counterpart
of the bound `‖T_m f‖_∞ ≤ ‖m‖₂ ‖f‖₂` for square-integrable symbols
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`): a multiplier whose symbol
differs from that of another by an integrable function differs from it, on `L¹ ∩ L²`, by an
operator from `L¹` to `L^∞`.
-/

public section

noncomputable section

open FourierTransform ENNReal

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The `L¹ → L^∞` bound for an integrable symbol.** If the bounded symbol `m` agrees almost
everywhere with an integrable `ψ`, then `‖T_m f‖_∞ ≤ ‖ψ‖₁ ‖f‖₁` for every `f ∈ L²`. -/
theorem eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one {m : Lp ℂ ∞ (volume : Measure E)}
    {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ) (hψ : MemLp ψ 1 volume) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F m f) ∞ volume ≤ eLpNorm ψ 1 volume * eLpNorm f 1 volume := by
  by_cases hf : MemLp f 1 volume
  swap
  · -- If `f ∉ L¹`, the bound is trivial unless `ψ = 0`, and then `T_m = 0`.
    rw [(memLp_iff_eLpNorm_of_ne_zero one_ne_zero).not.1 hf |> not_lt_top_iff.1]
    by_cases hψ0 : eLpNorm ψ 1 volume = 0
    · have hm0 : m = 0 := Lp.ext <| hm.trans <|
        (eLpNorm_eq_zero_iff one_ne_zero).1 hψ0 |>.trans (Lp.coeFn_zero ℂ ∞ volume).symm
      rw [hm0, fourierMultiplierCLM_zero, zero_apply,
        eLpNorm_congr_ae (Lp.coeFn_zero F 2 volume), eLpNorm_zero]
      exact zero_le
    · rw [ENNReal.mul_top hψ0]
      exact le_top
  -- On `L¹ ∩ L²`, `𝓕 f` is the Fourier integral of `f`, which is bounded by `‖f‖₁`.
  have hfi : Integrable f volume := memLp_one_iff_integrable.1 hf
  have hF : ⇑(𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 (f : E → F) := by
    simpa only [Lp.toLp_coeFn] using hfi.coeFn_fourier_toLp (Lp.memLp f)
  set g : E → F := fun ξ ↦ ψ ξ • 𝓕 f ξ
  have hgψ : eLpNorm g 1 volume ≤ eLpNorm ψ 1 volume * eLpNorm f 1 volume :=
    calc eLpNorm g 1 volume ≤ eLpNorm ψ 1 volume * eLpNorm (⇑(𝓕 f : Lp F 2 volume)) ∞ volume :=
          eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 1 (Lp.aestronglyMeasurable _)
      _ ≤ eLpNorm ψ 1 volume * eLpNorm f 1 volume := by
          rw [eLpNorm_congr_ae hF]
          gcongr
          exact TauCeti.eLpNorm_fourier_top_le _
  have hg₁ : MemLp g 1 volume := (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 <|
    hgψ.trans_lt (ENNReal.mul_lt_top hψ.eLpNorm_lt_top hf.eLpNorm_lt_top)
  have hgm : ⇑(m • 𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] g := by
    filter_upwards [coeFn_lpSMul (r := 2) m (𝓕 f), hm] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', h₂]
  have hg₂ : MemLp g 2 volume := (Lp.memLp _).ae_eq hgm
  have hT : fourierMultiplierCLM F m f = 𝓕⁻ (hg₂.toLp g) := by
    rw [fourierMultiplierCLM_apply]
    exact congrArg 𝓕⁻ (Lp.ext (hgm.trans hg₂.coeFn_toLp.symm))
  -- `T_m f` is the inverse Fourier integral of the integrable function `g`.
  have hgi : Integrable g volume := memLp_one_iff_integrable.1 hg₁
  have hTg : ⇑(fourierMultiplierCLM F m f) =ᵐ[volume] 𝓕 g ∘ Neg.neg := by
    rw [hT]
    filter_upwards [hgi.coeFn_fourierInv_toLp hg₂] with x hx
    rw [hx, Real.fourierInv_eq_fourier_neg, Function.comp_apply]
  calc eLpNorm (fourierMultiplierCLM F m f) ∞ volume = eLpNorm (𝓕 g) ∞ volume := by
        rw [eLpNorm_congr_ae hTg, eLpNorm_comp_measurePreserving
          hgi.continuous_fourier.aestronglyMeasurable (Measure.measurePreserving_neg volume)]
    _ ≤ eLpNorm g 1 volume := TauCeti.eLpNorm_fourier_top_le g
    _ ≤ eLpNorm ψ 1 volume * eLpNorm f 1 volume := hgψ

end MeasureTheory.Lp
