/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.MellinTransform.WeightedPlancherel
import TauCeti.Analysis.Fourier.FourierType.Mellin.Truncation
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MellinTransform.TruncatedInversion
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Mellin transform and its inverse as limits in mean

For a real number `c` let `X²_c` be the `L²` space of the measure `x ^ (2c - 1) dx` on `(0, ∞)`,
`TauCeti.mellinL2Measure c`. The Mellin integral of `f ∈ X²_c` on the line `Re s = c` need not
converge absolutely, and neither need the inverse integral of `G ∈ L²(ℝ)`. Both exist as limits in
mean of truncated integrals, for functions with values in a complex inner product space. (If the
space is not complete, every integral in these statements is `0` by convention.)

## Main results

* `TauCeti.exists_tendsto_eLpNorm_mellin_truncate`: for `f ∈ X²_c` the Mellin transforms on
  `Re s = c` of the truncations of `f` to `[1 / ρ, ρ]` converge in `L²(ℝ)` as `ρ → ∞`. If the
  Mellin transform of `f` converges absolutely on the line, it is the limit.
* `TauCeti.exists_tendsto_eLpNorm_mellinInv_truncate`: for `G ∈ L²(ℝ)` the truncated inverse
  integrals `(2π)⁻¹ ∫_{-T}^{T} x ^ (-(c + τ i)) G(τ) dτ` converge in `X²_c` as `T → ∞`.

The first limit is the case `p = q = 2` of
`TauCeti.FourierBound.exists_tendsto_eLpNorm_mellin_indicator_Icc`.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Definition 7.2 and Proposition 7.3, p. 203, Definition 7.7 and
  Lemma 7.8, p. 205, and Theorem 7.10, p. 206.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {c : ℝ}

/-- **The Mellin transform on `X²_c` as a limit in mean.** If `f` is square integrable for
`x ^ (2c - 1) dx` on `(0, ∞)`, then there is `F ∈ L²(ℝ)` to which the Mellin transforms on
`Re s = c` of the truncations of `f` to `[1 / ρ, ρ]` converge in `L²(ℝ)` as `ρ → ∞`. If moreover
the Mellin transform of `f` converges absolutely at `c`, then `F τ = mellin f (c + τ i)` for almost
every `τ`. -/
theorem exists_tendsto_eLpNorm_mellin_truncate {f : ℝ → E} (hf₂ : MemLp f 2 (mellinL2Measure c)) :
    ∃ F : ℝ → E, MemLp F 2 volume ∧
      Tendsto (fun ρ : ℝ ↦ eLpNorm
        (fun τ : ℝ ↦ mellin ((Icc ρ⁻¹ ρ).indicator f) (c + τ * I) - F τ) 2 volume)
        atTop (𝓝 0) ∧
      (MellinConvergent f c → F =ᵐ[volume] fun τ ↦ mellin f (c + τ * I)) := by
  by_cases hE : CompleteSpace E
  swap
  -- integrals with values in an incomplete space are `0` by convention
  · exact ⟨0, MemLp.zero, by simp [mellin, integral_of_not_completeSpace hE],
      fun _ ↦ by simp [mellin, integral_of_not_completeSpace hE, EventuallyEq]⟩
  obtain ⟨F, hF, -, hlim, hae⟩ :=
    (fourierBound_two_two (V := ℝ) (H := E)).exists_tendsto_eLpNorm_mellin_indicator_Icc
      ENNReal.ofNat_ne_top (memLp_mellinL2Measure_iff_multHaar.1 hf₂)
  exact ⟨F, hF, hlim, hae⟩

/-- **The inverse Mellin transform on `L²(ℝ)` as a limit in mean.** If `G` is square integrable on
`ℝ`, then there is `g`, square integrable for `x ^ (2c - 1) dx` on `(0, ∞)`, to which the truncated
inverse Mellin integrals `(2π)⁻¹ ∫_{-T}^{T} x ^ (-(c + τ i)) G(τ) dτ` converge in the `L²` norm for
`x ^ (2c - 1) dx` as `T → ∞`. -/
theorem exists_tendsto_eLpNorm_mellinInv_truncate {G : ℝ → E} (hG : MemLp G 2 volume) :
    ∃ g : ℝ → E, MemLp g 2 (mellinL2Measure c) ∧
      Tendsto (fun T : ℝ ↦ eLpNorm (fun x : ℝ ↦
          (2 * π)⁻¹ • (∫ τ in -T..T, (x : ℂ) ^ (-(c + τ * I)) • G τ) - g x)
        2 (mellinL2Measure c)) atTop (𝓝 0) := by
  by_cases hE : CompleteSpace E
  swap
  -- integrals with values in an incomplete space are `0` by convention
  · exact ⟨0, MemLp.zero, by
      simp only [intervalIntegral.integral_of_not_completeSpace hE, smul_zero, Pi.zero_apply,
        sub_zero, eLpNorm_fun_zero, tendsto_const_nhds]⟩
  -- `H` is `G` in the Fourier frequency variable, and `V` is its Fourier transform.
  set H : ℝ → E := fun y ↦ G (2 * π * y)
  have hH : MemLp H 2 volume :=
    hG.comp_continuousLinearEquiv (.smulLeft (Units.mk0 (2 * π) Real.two_pi_pos.ne'))
  set V : Lp E 2 (volume : Measure ℝ) := 𝓕 (hH.toLp H)
  refine ⟨fun x ↦ x ^ (-c) • V (Real.log x), ?_, ?_⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_rpow_neg_smul_comp_log_mellinL2Measure]
    exact Lp.eLpNorm_lt_top V
  set S : ℝ → Set ℝ := fun T ↦ (2 * π * ·) ⁻¹' Ioc (-T) T
  have hS (T : ℝ) : MeasurableSet (S T) := (by fun_prop : Measurable (2 * π * ·)) measurableSet_Ioc
  have htail : Tendsto (fun T ↦ eLpNorm H 2 (volume.restrict (S T)ᶜ)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_restrict_of_ae_eventually_notMem ENNReal.ofNat_ne_top hH
      (.of_forall fun T ↦ (hS T).compl.nullMeasurableSet) (.of_forall fun y ↦ ?_)
    filter_upwards [eventually_gt_atTop |2 * π * y|] with T hT
    exact notMem_compl_iff.2 ⟨(abs_lt.1 hT).1, (abs_lt.1 hT).2.le⟩
  refine htail.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hHT : MemLp ((S T).indicator H) 2 volume := hH.indicator (hS T).nullMeasurableSet
  have hHTi : Integrable ((S T).indicator H) := by
    have : IsFiniteMeasure (volume.restrict (S T)) := isFiniteMeasure_restrict.2 <| by
      simp only [S, preimage_const_mul_Ioc₀ _ _ Real.two_pi_pos]
      exact measure_Ioc_lt_top.ne
    have hi : IntegrableOn H (S T) := (hH.restrict (S T)).integrable one_le_two
    exact hi.integrable_indicator (hS T)
  symm
  calc eLpNorm (fun x : ℝ ↦ (2 * π)⁻¹ • (∫ τ in -T..T, (x : ℂ) ^ (-(c + τ * I)) • G τ) -
          x ^ (-c) • V (Real.log x)) 2 (mellinL2Measure c)
      = eLpNorm (𝓕 ((S T).indicator H) - (V : ℝ → E)) 2 volume := by
        rw [← eLpNorm_rpow_neg_smul_comp_log_mellinL2Measure c]
        refine eLpNorm_congr_ae ?_
        rw [EventuallyEq, ae_mellinL2Measure]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [inv_two_pi_smul_intervalIntegral_cpow_smul_eq G c hT hx, ← smul_sub, Pi.sub_apply]
    _ = eLpNorm ((S T).indicator H - H) 2 volume := by
        rw [← eLpNorm_congr_ae ((hHTi.coeFn_fourier_toLp hHT).sub .rfl),
          ← eLpNorm_congr_ae (Lp.coeFn_sub _ _), ← FourierTransform.fourier_sub,
          Lp.eLpNorm_fourier_eq, ← MemLp.toLp_sub, Lp.eNorm_toLp]
    _ = eLpNorm H 2 (volume.restrict (S T)ᶜ) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hS T).compl.nullMeasurableSet,
          indicator_compl, eLpNorm_sub_comm]

end TauCeti
