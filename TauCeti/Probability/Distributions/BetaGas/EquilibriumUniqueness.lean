/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Topology.Compactness.Normed

/-!
# Uniqueness of the logarithmic equilibrium measure

For a potential `V : ℝ → ℝ` whose weighted kernel is bounded below, the weighted logarithmic
energy `E_V(μ) = ∫ V dμ - ∫∫ log |x - y| dμ dμ` (`TauCeti.Probability.logarithmicEnergy`) has at
most one minimizer among probability measures, provided the minimum is finite and `V` is
integrable under the minimizers. For a continuous `V` with `V x ≥ c log |x|` near infinity for
some `c > 2` (the growth condition of the beta gas), every measure of finite energy integrates
`V`, so the minimizer exists and is unique.

The proof is the strict convexity of the energy. If `μ` and `ν` both minimize `E_V`, the midpoint
`ρ = (μ + ν) / 2` has energy
`E_V(ρ) = (E_V(μ) + E_V(ν)) / 2 - (2 C - A - B) / 4`,
where `A`, `B` and `C` are the integrals of `log |x - y|` against `μ ⊗ μ`, `ν ⊗ ν` and `μ ⊗ ν`.
The mixed integral is finite by `MeasureTheory.integrable_log_abs_sub_prod`, and
`A + B ≤ 2 C`, with equality only for `μ = ν`, is the conditional strict positive definiteness of
the logarithmic kernel (`MeasureTheory.integral_log_abs_sub_add_eq_iff`). Minimality of `μ` gives
`E_V(μ) ≤ E_V(ρ)`, which forces `A + B = 2 C`, hence `μ = ν`.

## Main results

* `TauCeti.Probability.eq_of_isMinOn_logarithmicEnergy`: two minimizers of finite energy under
  which `V` is integrable are equal.
* `TauCeti.Probability.integrable_of_logarithmicEnergy_ne_top`: under the growth condition, `V`
  is integrable against every measure of finite energy.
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
    exact integrable_log_abs_sub_smul_add_smul_prod hμμ hνν _ _
  have : NullSingletonClass ρ.toMeasure := by
    rw [hρ]
    infer_instance
  have hEρ := logarithmicEnergy_eq_integral_sub ρ ha hVρ hρρ
    (by rw [ProbabilityMeasure.toMeasure_prod]; exact Measure.ae_fst_ne_snd_prod _ _)
  rw [ProbabilityMeasure.toMeasure_prod, hρ, integral_log_abs_sub_smul_add_smul_prod hμμ hνν,
    integral_add_measure hVμ.smul_measure_nnreal hVν.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hEρ
  -- Minimality against `ρ` and against each other.
  have h₁ : logarithmicEnergy V μ ≤ logarithmicEnergy V ρ := hμ (mem_univ ρ)
  have h₂ : logarithmicEnergy V μ ≤ logarithmicEnergy V ν := hμ (mem_univ ν)
  have h₃ : logarithmicEnergy V ν ≤ logarithmicEnergy V μ := hν (mem_univ μ)
  rw [hEμ, hEρ, EReal.coe_le_coe_iff] at h₁
  rw [hEμ, hEν, EReal.coe_le_coe_iff] at h₂ h₃
  have hle := integral_log_abs_sub_add_le (by simp) hμμ hνν
  refine ProbabilityMeasure.toMeasure_injective
    ((integral_log_abs_sub_add_eq_iff (by simp) hμμ hνν).1 ?_)
  set A := ∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod μ.toMeasure
  set B := ∫ z, Real.log |z.1 - z.2| ∂ν.toMeasure.prod ν.toMeasure
  set C := ∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod ν.toMeasure
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat] at h₁
  norm_num at h₁
  linarith

/-- Under the growth condition, `log (1 + |x|)` is bounded by an affine function of the
confinement term, uniformly in `x`. -/
private theorem exists_log_one_add_abs_le {V : ℝ → ℝ} {c b : ℝ} (hc : 2 < c)
    (hgrowth : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|)
    (hb : ∀ x, b ≤ logarithmicConfinement V x) :
    ∃ M : ℝ, ∀ x, Real.log (1 + |x|) ≤ (logarithmicConfinement V x - b) / (c / 2 - 1) + M := by
  have hk : 0 < c / 2 - 1 := by linarith
  -- Near infinity, `log (1 + |x|)` is at most an affine function of the confinement term.
  have hev : ∀ᶠ x in cocompact ℝ, Real.log (1 + |x|) ≤
      (logarithmicConfinement V x + c / 2 * Real.log 2) / (c / 2 - 1) := by
    filter_upwards [TauCeti.eventually_mul_log_abs_le_of_eventually_le_div_log
      tendsto_abs_cocompact_atTop hgrowth,
      tendsto_abs_cocompact_atTop.eventually_ge_atTop 1] with x hx h1
    have hlog : Real.log (1 + |x|) ≤ Real.log 2 + Real.log |x| := by
      rw [← Real.log_mul two_ne_zero (by linarith : (0 : ℝ) < |x|).ne']
      exact Real.log_le_log (by positivity) (by linarith)
    rw [le_div_iff₀ hk, logarithmicConfinement_def]
    nlinarith
  obtain ⟨S, hS, hSc⟩ := mem_cocompact.mp hev
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨|b + c / 2 * Real.log 2| / (c / 2 - 1) + Real.log (1 + |R|), fun x ↦ ?_⟩
  have hM₁ : 0 ≤ Real.log (1 + |R|) := Real.log_nonneg (by linarith [abs_nonneg R])
  have hM₂ : (b + c / 2 * Real.log 2) / (c / 2 - 1) ≤
      |b + c / 2 * Real.log 2| / (c / 2 - 1) :=
    div_le_div_of_nonneg_right (le_abs_self _) hk.le
  have hq : 0 ≤ (logarithmicConfinement V x - b) / (c / 2 - 1) :=
    div_nonneg (sub_nonneg.2 (hb x)) hk.le
  by_cases hx : x ∈ S
  · have hxR : |x| ≤ |R| := by
      have := hR hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact this.trans (le_abs_self R)
    have := Real.log_le_log (by positivity) (by linarith : 1 + |x| ≤ 1 + |R|)
    have : 0 ≤ |b + c / 2 * Real.log 2| / (c / 2 - 1) := div_nonneg (abs_nonneg _) hk.le
    linarith
  · have hx : Real.log (1 + |x|) ≤
        (logarithmicConfinement V x + c / 2 * Real.log 2) / (c / 2 - 1) := hSc hx
    have hsplit : (logarithmicConfinement V x + c / 2 * Real.log 2) / (c / 2 - 1) =
        (logarithmicConfinement V x - b) / (c / 2 - 1) +
          (b + c / 2 * Real.log 2) / (c / 2 - 1) := by
      rw [← add_div]
      ring_nf
    linarith

/-- **Integrability of the potential from the growth condition.** Let `V` be measurable with
`c ≤ V x / log |x|` near infinity for some `c > 2`, and let its confinement term be bounded
below by `b`. Then `V` is integrable against every probability measure of finite weighted
energy. -/
theorem integrable_of_logarithmicEnergy_ne_top {V : ℝ → ℝ} (hV : Measurable V) {c b : ℝ}
    (hc : 2 < c) (hgrowth : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|)
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy V μ ≠ ⊤) : Integrable V μ.toMeasure := by
  have hconf := integrable_logarithmicConfinement_of_logarithmicEnergy_ne_top hV hb hμ
  obtain ⟨M, hbound⟩ := exists_log_one_add_abs_le hc hgrowth hb
  have hlog : Integrable (fun x ↦ Real.log (1 + |x|)) μ.toMeasure := by
    refine (((hconf.sub (integrable_const b)).div_const (c / 2 - 1)).add
      (integrable_const M)).mono'
      (Real.measurable_log.comp
        (measurable_const.add continuous_abs.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg x]))]
    exact hbound x
  refine ((hconf.add hlog).const_mul 2).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, logarithmicConfinement_def]
  ring

/-- **Existence and uniqueness of the logarithmic equilibrium measure.** Let `V` be continuous
with `c ≤ V x / log |x|` near infinity for some `c > 2`. Then `logarithmicEnergy V` has exactly
one minimizer among the probability measures on `ℝ`. -/
theorem existsUnique_isMinOn_logarithmicEnergy {V : ℝ → ℝ} (hV : Continuous V) {c : ℝ}
    (hc : 2 < c) (hgrowth : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|) :
    ∃! μ : ProbabilityMeasure ℝ, IsMinOn (logarithmicEnergy V) univ μ := by
  have hconf := tendsto_logarithmicConfinement_of_eventually_le_div_log hc hgrowth
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous hconf
  have hb' (x : ℝ) : b ≤ logarithmicConfinement V x := hb (mem_range_self x)
  obtain ⟨μ, hμ, hfin⟩ := exists_isMinOn_logarithmicEnergy hV hconf
  refine ⟨μ, hμ, fun ν hν ↦ ?_⟩
  have hfin' : logarithmicEnergy V ν ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (hν (mem_univ μ))
  exact (eq_of_isMinOn_logarithmicEnergy (coe_two_mul_le_logarithmicEnergyKernel hb') hμ hν
    hfin.ne (integrable_of_logarithmicEnergy_ne_top hV.measurable hc hgrowth hb' hfin.ne)
    (integrable_of_logarithmicEnergy_ne_top hV.measurable hc hgrowth hb' hfin')).symm

end TauCeti.Probability
