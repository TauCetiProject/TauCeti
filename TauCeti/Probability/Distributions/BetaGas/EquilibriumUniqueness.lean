/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Uniqueness of the logarithmic equilibrium measure

For a potential `V : ℝ → ℝ` whose weighted kernel is bounded below, the weighted logarithmic
energy `E_V(μ) = ∫ V dμ - ∫∫ log |x - y| dμ dμ` (`TauCeti.Probability.logarithmicEnergy`) has at
most one minimizer among probability measures, provided the minimum is finite and `V` is
integrable under the minimizers. For a continuous `V` with `V x ≥ c log |x|` near infinity for
some `c > 2` (the growth condition of the beta gas), every measure of finite energy integrates
`V` (`TauCeti.Probability.integrable_of_logarithmicEnergy_ne_top`), so the minimizer exists and
is unique.

The proof is the strict convexity of the energy. Suppose that `μ ≠ ν` both minimize `E_V`, and let
`A` and `B` be the integrals of `log |x - y|` against `μ ⊗ μ` and `ν ⊗ ν`. The self-energy
`ρ ↦ ∫∫ log |x - y| dρ dρ` is strictly concave on the atomless probability measures with
integrable pair logarithm (`MeasureTheory.strictConcaveOn_integral_log_abs_sub_prod`, which rests
on the conditional strict positive definiteness of the logarithmic kernel), and finite energy
puts `μ` and `ν` in this set. So the midpoint `ρ = (μ + ν) / 2` has
`∫∫ log |x - y| dρ dρ > (A + B) / 2`. Since `∫ V dρ` is the average of `∫ V dμ` and `∫ V dν`,
this gives `E_V(ρ) < (E_V(μ) + E_V(ν)) / 2 = E_V(μ)`, contradicting the minimality of `μ`.

## Main results

* `TauCeti.Probability.eq_of_isMinOn_logarithmicEnergy`: two minimizers of finite energy under
  which `V` is integrable are equal.
* `TauCeti.Probability.existsUnique_isMinOn_logarithmicEnergy`: existence and uniqueness of the
  minimizer for a continuous potential satisfying the growth condition.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Lemma 2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **Uniqueness of the logarithmic equilibrium measure.** Let the weighted kernel of `V` be
bounded below by `a`. Two minimizers `μ` and `ν` of `logarithmicEnergy V` are equal when the
minimum is finite and `V` is integrable under both. -/
theorem eq_of_isMinOn_logarithmicEnergy {V : ℝ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ ν : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) (hν : IsMinOn (logarithmicEnergy V) univ ν)
    (hfin : logarithmicEnergy V μ ≠ ⊤) (hVμ : Integrable V μ.toMeasure)
    (hVν : Integrable V ν.toMeasure) : μ = ν := by
  by_contra hne
  have hfin' : logarithmicEnergy V ν ≠ ⊤ := ne_top_of_le_ne_top hfin (hν (mem_univ μ))
  have := nullSingletonClass_of_logarithmicEnergy_ne_top hfin
  have := nullSingletonClass_of_logarithmicEnergy_ne_top hfin'
  have hμμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hfin
  have hνν := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVν hfin'
  have hEμ := logarithmicEnergy_eq_integral_sub μ ha hVμ hμμ
    (ae_fst_ne_snd_of_logarithmicEnergy_ne_top hfin)
  have hEν := logarithmicEnergy_eq_integral_sub ν ha hVν hνν
    (ae_fst_ne_snd_of_logarithmicEnergy_ne_top hfin')
  rw [ProbabilityMeasure.toMeasure_prod] at hμμ hνν hEμ hEν
  -- The midpoint `ρ = (μ + ν) / 2` is a probability measure of finite energy.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure ℝ,
      ρ.toMeasure = (2⁻¹ : ℝ≥0) • μ.toMeasure + (2⁻¹ : ℝ≥0) • ν.toMeasure := by
    refine ⟨⟨_, ⟨?_⟩⟩, rfl⟩
    simp [ENNReal.coe_inv, ENNReal.inv_two_add_inv_two]
  have hVρ : Integrable V ρ.toMeasure := by
    rw [hρ]
    exact hVμ.smul_measure_nnreal.add_measure hVν.smul_measure_nnreal
  have hρρ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ρ.prod ρ).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_prod, hρ]
    exact integrable_log_abs_sub_smul_add_smul_prod hμμ hνν
      (integrable_log_abs_sub_prod hμμ hνν) _ _
  have : NullSingletonClass ρ.toMeasure := by
    rw [hρ]
    infer_instance
  have hEρ := logarithmicEnergy_eq_integral_sub ρ ha hVρ hρρ
    (by rw [ProbabilityMeasure.toMeasure_prod]; exact Measure.ae_fst_ne_snd_prod _ _)
  rw [ProbabilityMeasure.toMeasure_prod, hρ,
    integral_add_measure hVμ.smul_measure_nnreal hVν.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hEρ
  -- Strict concavity of the self-energy at the midpoint, since `μ ≠ ν`.
  have hlt := (strictConcaveOn_integral_log_abs_sub_prod 1).2
    ⟨inferInstance, inferInstance, measure_univ, hμμ⟩
    ⟨inferInstance, inferInstance, measure_univ, hνν⟩
    (fun h ↦ hne (ProbabilityMeasure.toMeasure_injective h))
    (show (0 : ℝ≥0) < 2⁻¹ by norm_num) (show (0 : ℝ≥0) < 2⁻¹ by norm_num) (by norm_num)
  -- Minimality of `μ` against `ρ`, and of `μ` and `ν` against each other.
  have h₁ : logarithmicEnergy V μ ≤ logarithmicEnergy V ρ := hμ (mem_univ ρ)
  have h₂ : logarithmicEnergy V μ ≤ logarithmicEnergy V ν := hμ (mem_univ ν)
  have h₃ : logarithmicEnergy V ν ≤ logarithmicEnergy V μ := hν (mem_univ μ)
  rw [hEμ, hEρ, EReal.coe_le_coe_iff] at h₁
  rw [hEμ, hEν, EReal.coe_le_coe_iff] at h₂ h₃
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat] at h₁ hlt
  linarith

/-- **Existence and uniqueness of the logarithmic equilibrium measure.** Let `V` be continuous
with `c ≤ V x / log |x|` near infinity for some `c > 2`. Then `logarithmicEnergy V` has exactly
one minimizer among the probability measures on `ℝ`. -/
theorem existsUnique_isMinOn_logarithmicEnergy {V : ℝ → ℝ} (hV : Continuous V) {c : ℝ}
    (hc : 2 < c) (hgrowth : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|) :
    ∃! μ : ProbabilityMeasure ℝ, IsMinOn (logarithmicEnergy V) univ μ := by
  have hconf := tendsto_logarithmicConfinement_of_eventually_le_div_log hc hgrowth
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous hconf
  have hb' (x : ℝ) : b ≤ logarithmicConfinement V x := hb (mem_range_self x)
  obtain ⟨μ, hμ, hfin⟩ := exists_isMinOn_logarithmicEnergy hV.lowerSemicontinuous hconf
  refine ⟨μ, hμ, fun ν hν ↦ ?_⟩
  have hfin' : logarithmicEnergy V ν ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (hν (mem_univ μ))
  exact (eq_of_isMinOn_logarithmicEnergy (coe_two_mul_le_logarithmicEnergyKernel hb') hμ hν
    hfin.ne (integrable_of_logarithmicEnergy_ne_top hV.measurable hc hgrowth hb' hfin.ne)
    (integrable_of_logarithmicEnergy_ne_top hV.measurable hc hgrowth hb' hfin')).symm

end TauCeti.Probability
