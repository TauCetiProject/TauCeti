/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Mellin.Basic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Fourier
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.MultHaar.Truncation

/-!
# Boundary convergence of truncated Mellin transforms

Under a Fourier bound from `Lᵖ` to `Lᵠ`, compact truncations of a function with finite
power-weighted `Lᵖ(dt / t)` norm have Mellin transforms converging in `Lᵠ` on the corresponding
vertical line. The limit need not be given by an absolutely convergent Mellin integral; where the
Mellin integral does converge absolutely, it is the limit.
The source exponent is finite; the target exponent may be infinity.

`TauCeti.FourierBound.exists_tendsto_eLpNorm_mellin_indicator_Icc` constructs the limit,
bounds its norm by `(2π)^(1/q) A` times the weighted source norm, and identifies it with the Mellin
transform of `f` when that converges absolutely on the line.

For mean representations of a Banach couple, this gives convergence of both boundary traces
of the truncated Mellin strip functions. It is the approximation needed to pass from compact
representations to their complex interpolation limits.

## References

* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend.
  Sem. Mat. Univ. Padova 42 (1969), 15–26, Théorème 3.1.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal FourierTransform Real

namespace TauCeti

/-- A specified Fourier limit for logarithmic truncations gives the Mellin limit
on the vertical line after rescaling frequency by `1 / (2π)`. -/
theorem _root_.Filter.Tendsto.eLpNorm_mellin_indicator_Icc_of_fourier
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {q : ℝ≥0∞}
    {f v : ℝ → X} {σ : ℝ}
    (hlim : Tendsto (fun ρ : ℝ ↦ eLpNorm
      (𝓕 (fun u ↦ (Icc ρ⁻¹ ρ).indicator (fun t ↦ t ^ σ • f t) (Real.exp (-u))) - v)
        q volume) atTop (𝓝 0)) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm (fun s : ℝ ↦
      mellin ((Icc ρ⁻¹ ρ).indicator f) (σ + s * I) - v ((2 * π)⁻¹ • s)) q volume)
        atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)))
    hlim (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  refine h.congr fun ρ ↦ ?_
  simpa only [mellin_eq_fourier_exp_neg, indicator_smul_apply, Module.finrank_self,
    Nat.cast_one, abs_of_pos Real.two_pi_pos, Pi.sub_apply] using
    (Measure.eLpNorm_comp_inv_smul volume
      (𝓕 (fun u ↦ (Icc ρ⁻¹ ρ).indicator (fun t ↦ t ^ σ • f t) (Real.exp (-u))) - v)
      Real.two_pi_pos.ne' q).symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}

/-- A Fourier bound gives an `Lᵠ` limit, as `ρ → ∞`, of Mellin transforms truncated to
`[1 / ρ, ρ]`, on every vertical line where the power-weighted input is in finite
`Lᵖ(dt / t)`. The limit has the same bound as the absolutely convergent Mellin transform, and is
almost everywhere equal to it when the Mellin integral converges absolutely on the line. -/
theorem FourierBound.exists_tendsto_eLpNorm_mellin_indicator_Icc
    (h : FourierBound X ℝ p q A) (hp : p ≠ ⊤) {f : ℝ → X} {σ : ℝ}
    (hf : MemLp (fun t ↦ t ^ σ • f t) p multHaar) :
    ∃ g : ℝ → X, MemLp g q volume ∧
      eLpNorm g q volume ≤ ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)) * A *
        eLpNorm (fun t ↦ t ^ σ • f t) p multHaar ∧
      Tendsto (fun ρ : ℝ ↦ eLpNorm
        ((fun s : ℝ ↦ mellin ((Icc ρ⁻¹ ρ).indicator f) ((σ : ℂ) + s * I)) - g) q volume)
        atTop (𝓝 0) ∧
      (MellinConvergent f σ → g =ᵐ[volume] fun s : ℝ ↦ mellin f ((σ : ℂ) + s * I)) := by
  -- In the variable `u = -log t` the weighted function is `w`.
  let w : ℝ → X := fun u ↦ Real.exp (-u) ^ σ • f (Real.exp (-u))
  have hw : MemLp w p volume := hf.comp_measurePreserving measurePreserving_exp_neg
  obtain ⟨hWi, hWlim⟩ := hf.integrable_and_tendsto_indicator_Icc_exp_neg hp
  obtain ⟨v, hv, hlim, hae⟩ := h.exists_tendsto_eLpNorm_fourier hw hWi hWlim
  replace hv := hv.trans_eq (congrArg _
    (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable measurePreserving_exp_neg))
  let g : ℝ → X := fun s ↦ v ((2 * π)⁻¹ • s)
  have hscale (v : ℝ → X) :
      eLpNorm (fun s : ℝ ↦ v ((2 * π)⁻¹ • s)) q volume =
        ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)) * eLpNorm v q volume := by
    simpa only [Module.finrank_self, Nat.cast_one, abs_of_pos (by positivity : 0 < 2 * π)] using
      Measure.eLpNorm_comp_inv_smul volume v (by positivity : 2 * π ≠ 0) q
  have hg : MemLp g q volume := by
    apply (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2
    rw [hscale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top _)
  refine ⟨g, hg, ?_, ?_, fun hm ↦ ?_⟩
  · rw [hscale, mul_assoc]
    gcongr 1
  · exact hlim.eLpNorm_mellin_indicator_Icc_of_fourier (f := f) (σ := σ)
  · have hi : Integrable w := hm.integrable_exp_neg_rpow_smul
    have hmellin : (fun s : ℝ ↦ mellin f ((σ : ℂ) + s * I)) = 𝓕 w ∘ ((2 * π)⁻¹ • ·) :=
      funext fun s ↦ mellin_eq_fourier_exp_neg f σ s
    rw [hmellin]
    exact (Measure.quasiMeasurePreserving_smul volume
      (inv_ne_zero Real.two_pi_pos.ne')).ae_eq_comp (hae hi)

end TauCeti
