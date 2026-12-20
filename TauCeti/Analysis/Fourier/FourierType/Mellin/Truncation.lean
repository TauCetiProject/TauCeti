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
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Boundary convergence of truncated Mellin transforms

Under a Fourier bound from `Lᵖ` to `Lᵠ`, compact truncations of a function with finite
power-weighted `Lᵖ(dt / t)` norm have Mellin transforms converging in `Lᵠ` on the corresponding
vertical line. The limit need not be given by an absolutely convergent Mellin integral; where the
Mellin integral does converge absolutely, it is the limit.
The target exponent may be infinity. A Fourier bound with source exponent `∞` exists only for
`X = 0` (`TauCeti.FourierBound.ne_top`), or for incomplete `X`, where every integral is `0` by
convention.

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

omit [NormedSpace ℂ X] in
private theorem tendsto_log_truncations {w : ℝ → X} (hf : MemLp w p multHaar) (hp : p ≠ ⊤) :
    Tendsto (fun ρ : ℝ ↦ ((hf.indicator (s := Icc ρ⁻¹ ρ)
        measurableSet_Icc.nullMeasurableSet).comp_measurePreserving measurePreserving_exp_neg).toLp
          fun t ↦ (Icc ρ⁻¹ ρ).indicator w (Real.exp (-t)))
      atTop (𝓝 ((hf.comp_measurePreserving measurePreserving_exp_neg).toLp
        fun t ↦ w (Real.exp (-t)))) := by
  -- The omitted portions tend to zero in the weighted source norm.
  have hmem : ∀ᵐ t ∂multHaar, ∀ᶠ ρ : ℝ in atTop, t ∉ (Icc ρ⁻¹ ρ)ᶜ := by
    filter_upwards [ae_pos_multHaar] with t ht
    filter_upwards [eventually_ge_atTop t, eventually_ge_atTop t⁻¹] with ρ h₁ h₂
    exact notMem_compl_iff.2 ⟨inv_le_of_inv_le₀ ht h₂, h₁⟩
  have htail := tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp hf
    (.of_forall fun _ : ℝ ↦ measurableSet_Icc.compl.nullMeasurableSet) hmem
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2
  convert htail using 1
  ext ρ
  calc
    eLpNorm ((fun t ↦ (Icc ρ⁻¹ ρ).indicator w (Real.exp (-t))) -
          fun t ↦ w (Real.exp (-t))) p volume =
        eLpNorm ((Icc ρ⁻¹ ρ).indicator w - w) p multHaar :=
      eLpNorm_comp_measurePreserving
        ((MemLp.indicator measurableSet_Icc.nullMeasurableSet hf).sub hf).aestronglyMeasurable
        measurePreserving_exp_neg
    _ = _ := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.compl.nullMeasurableSet,
        Set.indicator_compl, eLpNorm_sub_comm]

private theorem exists_fourier_log_truncation_limit (h : FourierBound X ℝ p q A)
    {w : ℝ → X} (hf : MemLp w p multHaar) :
    ∃ v : Lp X q volume, eLpNorm v q volume ≤ A * eLpNorm w p multHaar ∧
      Tendsto (fun ρ : ℝ ↦ eLpNorm
        (𝓕 (fun t : ℝ ↦ (Icc ρ⁻¹ ρ).indicator w (Real.exp (-t))) - (v : ℝ → X)) q volume)
        atTop (𝓝 0) ∧
      (Integrable (fun t : ℝ ↦ w (Real.exp (-t))) →
        v =ᵐ[volume] 𝓕 fun t : ℝ ↦ w (Real.exp (-t))) := by
  by_cases hX : CompleteSpace X ∧ Nontrivial X
  swap
  · -- The Fourier integral vanishes: by convention if `X` is incomplete, and trivially if `X = 0`.
    have h0 (u : ℝ → X) : 𝓕 u = 0 := by
      ext ξ
      rcases not_and_or.1 hX with hc | hn
      · simp [Real.fourier_eq, integral_of_not_completeSpace hc]
      · have := not_nontrivial_iff_subsingleton.1 hn
        exact Subsingleton.elim _ _
    have hv : ((0 : Lp X q volume) : ℝ → X) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
    refine ⟨0, by rw [eLpNorm_congr_ae hv, eLpNorm_zero]; exact zero_le, ?_,
      fun _ ↦ by rw [h0]; exact hv⟩
    refine tendsto_const_nhds.congr fun ρ ↦ ?_
    rw [h0, zero_sub, eLpNorm_neg, eLpNorm_congr_ae hv, eLpNorm_zero]
  obtain ⟨_, _⟩ := hX
  -- A Fourier bound on a nonzero Banach space has a finite source exponent.
  have hp := h.ne_top
  let G : ℝ → X := fun t ↦ w (Real.exp (-t))
  let Gρ : ℝ → ℝ → X := fun ρ t ↦ (Icc ρ⁻¹ ρ).indicator w (Real.exp (-t))
  have hG : MemLp G p volume := hf.comp_measurePreserving measurePreserving_exp_neg
  have hGρ (ρ : ℝ) : MemLp (Gρ ρ) p volume :=
    (MemLp.indicator measurableSet_Icc.nullMeasurableSet hf).comp_measurePreserving
      measurePreserving_exp_neg
  have hiρ {ρ : ℝ} (hρ : 0 < ρ) : Integrable (Gρ ρ) volume := by
    have : IsFiniteMeasure (multHaar.restrict (Icc ρ⁻¹ ρ)) :=
      isFiniteMeasure_restrict.2 (multHaar_Icc_lt_top (inv_pos.2 hρ) _).ne
    have hi : IntegrableOn w (Icc ρ⁻¹ ρ) multHaar := (hf.restrict _).integrable Fact.out
    exact measurePreserving_exp_neg.integrable_comp_of_integrable
      (hi.integrable_indicator measurableSet_Icc)
  -- Apply the bounded Fourier operator to the convergent logarithmic truncations.
  obtain ⟨U, hUA, hU⟩ := fourierBound_iff.1 h
  have hlim := U.continuous.tendsto (hG.toLp G) |>.comp (tendsto_log_truncations hf hp)
  refine ⟨U (hG.toLp G), ?_, ?_, fun hi ↦ ?_⟩
  · have hnorm : eLpNorm (hG.toLp G) p volume = eLpNorm w p multHaar := by
      rw [eLpNorm_congr_ae hG.coeFn_toLp]
      exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable measurePreserving_exp_neg
    rw [← hnorm]
    exact U.eLpNorm_apply_le_of_norm_le hUA _
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim).congr'
      ((eventually_gt_atTop 0).mono fun ρ hρ ↦ eLpNorm_congr_ae ?_)
    exact ((hU _ ((hiρ hρ).congr (hGρ ρ).coeFn_toLp.symm)).trans
      (.of_forall (Real.fourier_congr_ae (hGρ ρ).coeFn_toLp))).sub .rfl
  · exact (hU _ (hi.congr hG.coeFn_toLp.symm)).trans
      (.of_forall (Real.fourier_congr_ae hG.coeFn_toLp))

/-- A Fourier bound gives an `Lᵠ` limit, as `ρ → ∞`, of Mellin transforms truncated to
`[1 / ρ, ρ]`, on every vertical line where the power-weighted input is in finite
`Lᵖ(dt / t)`. The limit has the same bound as the absolutely convergent Mellin transform, and is
almost everywhere equal to it when the Mellin integral converges absolutely on the line. -/
theorem FourierBound.exists_tendsto_eLpNorm_mellin_indicator_Icc
    (h : FourierBound X ℝ p q A) {f : ℝ → X} {σ : ℝ}
    (hf : MemLp (fun t ↦ t ^ σ • f t) p multHaar) :
    ∃ g : ℝ → X, MemLp g q volume ∧
      eLpNorm g q volume ≤ ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)) * A *
        eLpNorm (fun t ↦ t ^ σ • f t) p multHaar ∧
      Tendsto (fun ρ : ℝ ↦ eLpNorm
        ((fun s : ℝ ↦ mellin ((Icc ρ⁻¹ ρ).indicator f) ((σ : ℂ) + s * I)) - g) q volume)
        atTop (𝓝 0) ∧
      (MellinConvergent f σ → g =ᵐ[volume] fun s : ℝ ↦ mellin f ((σ : ℂ) + s * I)) := by
  obtain ⟨v, hv, hlim, hae⟩ := exists_fourier_log_truncation_limit h hf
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
    congr 1
    ext s
    simp only [Pi.sub_apply, g]
    congr 1
    rw [mellin_eq_fourier_exp_neg]
    simp only [indicator_smul_apply]
  · have hi : Integrable fun u : ℝ ↦ Real.exp (-u) ^ σ • f (Real.exp (-u)) := by
      refine ((mellinConvergent_ofReal_iff_integrable_exp_smul f σ).1 hm).congr
        (.of_forall fun u ↦ ?_)
      simp only [← Real.exp_mul, neg_mul, mul_comm σ u]
    simpa only [g, mellin_eq_fourier_exp_neg, Function.comp_def] using
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Real.two_pi_pos.ne')).ae_eq_comp
        (hae hi)

end TauCeti
