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
import TauCeti.MeasureTheory.Function.Lp.Restriction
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
  -- In the variable `u = -log t` the weighted function is `w`, and its truncations are `W ρ`.
  let w : ℝ → X := fun u ↦ Real.exp (-u) ^ σ • f (Real.exp (-u))
  let W : ℝ → ℝ → X := fun ρ u ↦ (Icc ρ⁻¹ ρ).indicator (fun t ↦ t ^ σ • f t) (Real.exp (-u))
  have hw : MemLp w p volume := hf.comp_measurePreserving measurePreserving_exp_neg
  have hWi : ∀ᶠ ρ in atTop, Integrable (W ρ) := (eventually_gt_atTop 0).mono fun ρ hρ ↦
    measurePreserving_exp_neg.integrable_comp_of_integrable <|
      ((hf.restrict (Icc ρ⁻¹ ρ)).integrableOn_of_subset Fact.out subset_rfl
        (multHaar_Icc_lt_top (inv_pos.2 hρ) ρ).ne).integrable_indicator measurableSet_Icc
  have hWlim : Tendsto (fun ρ ↦ eLpNorm (W ρ - w) p volume) atTop (𝓝 0) :=
    (tendsto_eLpNorm_indicator_Icc_inv_sub_multHaar hp hf).congr fun ρ ↦
      (eLpNorm_comp_measurePreserving
        ((hf.indicator measurableSet_Icc.nullMeasurableSet).sub hf).aestronglyMeasurable
        measurePreserving_exp_neg).symm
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
  · have hlim' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)))
      hlim (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hlim'
    convert hlim' using 1
    ext ρ
    rw [← hscale]
    congr 1; ext s
    simp only [Pi.sub_apply, g]
    congr 1
    rw [mellin_eq_fourier_exp_neg]
    simp only [W, indicator_smul_apply]
  · have hi : Integrable w := by
      refine ((mellinConvergent_ofReal_iff_integrable_exp_smul f σ).1 hm).congr
        (.of_forall fun u ↦ ?_)
      simp only [w, ← Real.exp_mul, neg_mul, mul_comm σ u]
    have hmellin : (fun s : ℝ ↦ mellin f ((σ : ℂ) + s * I)) = 𝓕 w ∘ ((2 * π)⁻¹ • ·) :=
      funext fun s ↦ mellin_eq_fourier_exp_neg f σ s
    rw [hmellin]
    exact (Measure.quasiMeasurePreserving_smul volume
      (inv_ne_zero Real.two_pi_pos.ne')).ae_eq_comp (hae hi)

end TauCeti
