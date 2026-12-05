/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Probability.LittlewoodOfford.Concentration
public import TauCeti.Probability.LittlewoodOfford.XNorm
import Mathlib.Analysis.Complex.Isometry
import TauCeti.MeasureTheory.Integral.Lebesgue.BallBound

/-!
# Concentration probabilities controlled by level sets of the x-norm

For a law `ν` on `ℂ`, a parameter `0 ≤ μ ≤ 2` and weights `v : ι → ℂ`, the concentration
probability `P_μ(v)` (`TauCeti.Probability.concentrationProb`) has a Fourier representation as a
Gaussian average of a product of factors, one for each weight. After the change of variables
`ξ ↦ conj ξ`, the factor of `vᵢ` at `ξ` is at most `exp (-4 μ ‖ξ vᵢ‖ₓ²)`, where `‖·‖ₓ` is the
x-norm of `ν` (`TauCeti.Probability.xNorm`). Hence `P_μ(v)` is at most the Gaussian average of
`exp (-4 μ ∑ᵢ ‖ξ vᵢ‖ₓ²)`.

Splitting this integrand at a level `s`, and controlling the Gaussian average by the integrals over
closed unit discs, bounds `P_μ(v)` by the largest volume of the part of a closed unit disc on which
`μ ∑ᵢ ‖ξ vᵢ‖ₓ² ≤ s`, plus an error `exp (-4 s)`. This is how Tao and Vu reduce their forward
Littlewood–Offord theorem (Theorem 6.6) to the level set estimate (Lemma 6.7). For a weight
`vᵢ` repeated `Lᵢ²` times, the condition `μ ∑ ‖ξ vᵢ‖ₓ² ≤ s` forces `‖ξ vᵢ‖ₓ ≤ √s / (√μ Lᵢ)` for
every `i`, which is the level set of Lemma 6.7.

## Main results

* `TauCeti.Probability.ofReal_concentrationProb_le_lintegral_exp_xNorm`: the bound
  `P_μ(v) ≤ ∫ exp (-4 μ ∑ᵢ ‖ξ vᵢ‖ₓ²) exp (-π |ξ|²) dξ` for `μ ≤ 2` (Tao–Vu, (12)).
* `TauCeti.Probability.ofReal_concentrationProb_le_mul_iSup_volume_add`: for `μ ≤ 2` and every
  level `s`, `P_μ(v) ≤ (2 e^π / π) (m + π e^{-4 s})`, where `m` is the supremum over `ξ₀` of the
  volume of `{ξ | |ξ - ξ₀| ≤ 1, μ ∑ᵢ ‖ξ vᵢ‖ₓ² ≤ s}`.
* `TauCeti.Probability.ofReal_concentrationProb_comp_sigmaFst_le_mul_iSup_volume_add`: the same
  bound for repeated weights, with the level set cut out by one condition per distinct weight.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Lemma 5.2, formula (12) and the proof of Theorem 6.6 assuming Lemma 6.7,
  https://arxiv.org/abs/0708.2895.
-/

public section

open Complex Finset MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **The Fourier bound by x-norms** (Tao–Vu, formula (12)). For `μ ≤ 2`, the concentration
probability is at most the Gaussian average of `exp (-4 μ ∑ᵢ ‖ξ vᵢ‖ₓ²)`:
`P_μ(v) ≤ ∫ exp (-4 μ ∑ᵢ ‖ξ vᵢ‖ₓ²) exp (-π |ξ|²) dξ`. -/
theorem ofReal_concentrationProb_le_lintegral_exp_xNorm (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) (v : ι → ℂ) :
    ENNReal.ofReal (concentrationProb ν μ v) ≤ ∫⁻ ξ,
      ENNReal.ofReal (rexp (-(4 * μ * ∑ i, xNorm ν (ξ * v i) ^ 2))) *
        ENNReal.ofReal (rexp (-π * ‖ξ‖ ^ 2)) := by
  set G : ℂ → ℝ := fun ξ ↦
    (∏ i, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2)) * rexp (-π * ‖ξ‖ ^ 2)
  have hμ' : (μ : ℝ) / 2 ≤ 1 := (div_le_one two_pos).2 (by exact_mod_cast hμ)
  have hfac (ξ : ℂ) (i : ι) :
      0 ≤ 1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2 :=
    add_nonneg (sub_nonneg.2 hμ') (by positivity)
  have hG : 0 ≤ G := fun ξ ↦ mul_nonneg (prod_nonneg fun i _ ↦ hfac ξ i) (exp_pos _).le
  -- Complex conjugation preserves the Lebesgue measure on `ℂ`.
  have hconj := conjLIE.measurePreserving.lintegral_comp_emb
    conjLIE.toHomeomorph.measurableEmbedding fun ξ ↦ ENNReal.ofReal (G ξ)
  simp only [conjLIE_apply] at hconj
  calc ENNReal.ofReal (concentrationProb ν μ v) = ENNReal.ofReal (∫ ξ, G ξ) := by
        rw [concentrationProb_eq_integral ν hμ]
    _ ≤ ‖∫ ξ, G ξ‖ₑ := Real.ofReal_le_eNorm _
    _ ≤ ∫⁻ ξ, ‖G ξ‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ξ, ENNReal.ofReal (G (conj ξ)) := by rw [lintegral_eNorm_of_nonneg hG, hconj]
    _ ≤ _ := lintegral_mono fun ξ ↦ ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [G, norm_conj]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ ↦ hfac _ i) fun i _ ↦ ?_
  have harg : 2 * (π : ℂ) * conj (v i) * conj ξ = 2 * π * conj (ξ * v i) := by
    rw [map_mul]
    ring
  rw [harg]
  exact one_sub_div_two_add_div_two_mul_norm_charFun_sq_le_exp ν μ (ξ * v i)

/-- **Concentration probabilities are controlled by level sets of the x-norm** (Tao–Vu, proof of
Theorem 6.6 assuming Lemma 6.7). For `μ ≤ 2` and every level `s`,
`P_μ(v) ≤ (2 e^π / π) (m + π e^{-4 s})`, where `m` is the supremum over `ξ₀ ∈ ℂ` of the volume of
the set of `ξ` with `|ξ - ξ₀| ≤ 1` and `μ ∑ᵢ ‖ξ vᵢ‖ₓ² ≤ s`. -/
theorem ofReal_concentrationProb_le_mul_iSup_volume_add (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) (v : ι → ℂ) (s : ℝ) :
    ENNReal.ofReal (concentrationProb ν μ v) ≤ ENNReal.ofReal (2 * rexp π / π) *
      ((⨆ ξ₀, volume (closedBall ξ₀ 1 ∩ {ξ | μ * ∑ i, xNorm ν (ξ * v i) ^ 2 ≤ s})) +
        ENNReal.ofReal (π * rexp (-(4 * s)))) := by
  set S := {ξ : ℂ | μ * ∑ i, xNorm ν (ξ * v i) ^ 2 ≤ s}
  -- The integrand is at most the indicator of a measurable hull of `S` plus `exp (-4 s)`.
  set T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set g : ℂ → ℝ≥0∞ := fun ξ ↦ T.indicator 1 ξ + ENNReal.ofReal (rexp (-(4 * s)))
  have hg : Measurable g := (measurable_one.indicator hT).add measurable_const
  have hle (ξ : ℂ) : ENNReal.ofReal (rexp (-(4 * μ * ∑ i, xNorm ν (ξ * v i) ^ 2))) ≤ g ξ := by
    have h0 : 0 ≤ (μ : ℝ) * ∑ i, xNorm ν (ξ * v i) ^ 2 := by positivity
    by_cases hξ : ξ ∈ S
    · refine le_add_right ?_
      rw [indicator_of_mem (subset_toMeasurable _ _ hξ), Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith))
    · have hlt : s < μ * ∑ i, xNorm ν (ξ * v i) ^ 2 := not_le.1 hξ
      exact le_add_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
  have hM (ξ₀ : ℂ) : ∫⁻ ξ in closedBall ξ₀ 1, g ξ ≤
      (⨆ ξ₀, volume (closedBall ξ₀ 1 ∩ S)) + ENNReal.ofReal (π * rexp (-(4 * s))) := by
    have hind : ∫⁻ ξ in closedBall ξ₀ 1, T.indicator 1 ξ = volume (closedBall ξ₀ 1 ∩ S) := by
      rw [lintegral_indicator_one hT, Measure.restrict_apply hT,
        Measure.measure_toMeasurable_inter_of_sfinite measurableSet_closedBall, inter_comm]
    have hconst : ∫⁻ _ in closedBall ξ₀ 1, ENNReal.ofReal (rexp (-(4 * s))) =
        ENNReal.ofReal (π * rexp (-(4 * s))) := by
      rw [setLIntegral_const, Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le,
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
      simp [mul_comm]
    rw [lintegral_add_right _ measurable_const, hind, hconst]
    exact add_le_add_left (le_iSup (fun ξ₀ ↦ volume (closedBall ξ₀ 1 ∩ S)) ξ₀) _
  calc ENNReal.ofReal (concentrationProb ν μ v)
      ≤ ∫⁻ ξ, ENNReal.ofReal (rexp (-(4 * μ * ∑ i, xNorm ν (ξ * v i) ^ 2))) *
          ENNReal.ofReal (rexp (-π * ‖ξ‖ ^ 2)) :=
        ofReal_concentrationProb_le_lintegral_exp_xNorm ν hμ v
    _ ≤ ∫⁻ ξ, g ξ * ENNReal.ofReal (rexp (-π * ‖ξ‖ ^ 2)) :=
        lintegral_mono fun ξ ↦ by gcongr; exact hle ξ
    _ ≤ _ := Complex.lintegral_mul_ofReal_exp_neg_pi_mul_sq_norm_le hg hM

/-- **Level sets for repeated weights.** If the weight `vᵢ` is repeated once for every element of
a finite type `η i`, then for `μ ≤ 2` and every level `s`, `P_μ(v ∘ Sigma.fst)` is at most
`(2 e^π / π) (m + π e^{-4 s})`, where `m` is the supremum over `ξ₀ ∈ ℂ` of the volume of the set of
`ξ` with `|ξ - ξ₀| ≤ 1` and `μ #(η i) ‖ξ vᵢ‖ₓ² ≤ s` for every `i`. With `#(η i) = Lᵢ²` and
`s = t²` this is the set of `ξ` with `‖ξ vᵢ‖ₓ ≤ t / (√μ Lᵢ)` for every `i`. -/
theorem ofReal_concentrationProb_comp_sigmaFst_le_mul_iSup_volume_add (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) {η : ι → Type*} [∀ i, Fintype (η i)]
    (v : ι → ℂ) (s : ℝ) :
    ENNReal.ofReal (concentrationProb ν μ (v ∘ Sigma.fst : (i : ι) × η i → ℂ)) ≤
      ENNReal.ofReal (2 * rexp π / π) * ((⨆ ξ₀, volume (closedBall ξ₀ 1 ∩
        {ξ | ∀ i, μ * Fintype.card (η i) * xNorm ν (ξ * v i) ^ 2 ≤ s})) +
          ENNReal.ofReal (π * rexp (-(4 * s)))) := by
  refine (ofReal_concentrationProb_le_mul_iSup_volume_add ν hμ _ s).trans ?_
  gcongr with ξ₀ ξ
  intro hξ i
  simp only [Function.comp_apply, Fintype.sum_sigma, sum_const, card_univ, nsmul_eq_mul] at hξ
  calc (μ : ℝ) * Fintype.card (η i) * xNorm ν (ξ * v i) ^ 2
      = μ * (Fintype.card (η i) * xNorm ν (ξ * v i) ^ 2) := mul_assoc _ _ _
    _ ≤ μ * ∑ j, Fintype.card (η j) * xNorm ν (ξ * v j) ^ 2 :=
        mul_le_mul_of_nonneg_left (single_le_sum (f := fun j ↦ (Fintype.card (η j) : ℝ) *
          xNorm ν (ξ * v j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i)) μ.coe_nonneg
    _ ≤ s := hξ

end TauCeti.Probability
