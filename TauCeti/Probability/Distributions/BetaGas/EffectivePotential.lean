/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The effective potential of a logarithmic energy minimizer

For an external potential `V` and a probability measure `μ` on `ℝ`, the effective potential is
`V x - 2 ∫ log |x - y| dμ(y)`. Suppose that the energy kernel `logarithmicEnergyKernel V` is
bounded below, and that `μ` minimizes the weighted logarithmic energy
`E_V(ν) = ∫ V dν - ∫∫ log |x - y| dν dν`, with `V` integrable against `μ`. Then the effective
potential satisfies the Euler–Lagrange conditions of the minimization problem. Let `C` be the
integral of the effective potential against `μ`. Then:

* every probability measure `ν` of finite energy with `V` integrable and an integrable mixed
  logarithm against `ν ⊗ μ` integrates the effective potential to at least `C`;
* if `μ` has finite energy, the effective potential equals `C` for `μ`-almost every `x`;
* if `μ` has finite energy and `V` is continuous with logarithmic confinement
  `logarithmicConfinement V` bounded below, the effective potential is at least `C` at each of
  its points of continuity, in particular at every point outside the support of `μ`.

The first condition is the derivative at `t = 0` of the energy of `(1 - t) μ + t ν`. The second
compares `μ` with its conditionings on sets of positive measure. The third compares it with the
uniform laws on small intervals.

## Main definitions

* `TauCeti.Probability.logarithmicEffectivePotential`: the effective potential
  `V x - 2 ∫ log |x - y| dμ(y)`.

## Main statements

* `TauCeti.Probability.integral_logarithmicEffectivePotential_le_of_isMinOn`: the first-order
  condition against admissible competitors.
* `TauCeti.Probability.ae_logarithmicEffectivePotential_eq_of_isMinOn`: the effective potential
  of a minimizer is constant almost everywhere for the minimizer.
* `TauCeti.Probability.integral_logarithmicEffectivePotential_le_of_continuousAt` and
  `TauCeti.Probability.integral_logarithmicEffectivePotential_le_of_notMem_support`: the
  inequality at continuity points and off the support.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
  Lemma 2.6.2 and (2.6.9)–(2.6.10).
* E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Theorem I.1.3.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The effective potential `V x - 2 ∫ log |x - y| dμ(y)` of a probability measure `μ` on `ℝ` in
the external potential `V`. For a minimizer `μ` of finite weighted logarithmic energy, with `V`
integrable against `μ` and the energy kernel bounded below, it is constant almost everywhere for
`μ`. If moreover `V` is continuous with logarithmic confinement bounded below, it is at least that
constant off the support of `μ`. -/
def logarithmicEffectivePotential (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  V x - 2 * ∫ y, Real.log |x - y| ∂μ.toMeasure

theorem logarithmicEffectivePotential_def (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    logarithmicEffectivePotential V μ x = V x - 2 * ∫ y, Real.log |x - y| ∂μ.toMeasure := by
  rw [logarithmicEffectivePotential]

variable {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

/-- The effective potential is integrable against `ν` when `V` is and the pair logarithm is
integrable against `ν ⊗ μ`. -/
theorem integrable_logarithmicEffectivePotential {ν : Measure ℝ} (hV : Integrable V ν)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod μ.toMeasure)) :
    Integrable (logarithmicEffectivePotential V μ) ν := by
  rw [funext (logarithmicEffectivePotential_def V μ)]
  exact hV.sub (hlog.integral_prod_left.const_mul 2)

/-- The integral of the effective potential against `ν` is
`∫ V dν - 2 ∫∫ log |x - y| d(ν ⊗ μ)`. -/
theorem integral_logarithmicEffectivePotential {ν : Measure ℝ} [SFinite ν]
    (hV : Integrable V ν)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod μ.toMeasure)) :
    ∫ x, logarithmicEffectivePotential V μ x ∂ν =
      ∫ x, V x ∂ν - 2 * ∫ z : ℝ × ℝ, Real.log |z.1 - z.2| ∂ν.prod μ.toMeasure := by
  simp only [logarithmicEffectivePotential_def]
  rw [integral_sub hV (hlog.integral_prod_left.const_mul 2), integral_const_mul,
    integral_prod _ hlog]

/-- Minimality of `μ` against the mixture `(1 - t) • μ + t • ν`, written as an inequality
between the real energies of the two measures. -/
private theorem le_of_isMinOn_mixture {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hmin : IsMinOn (logarithmicEnergy V) univ μ) {ν : ProbabilityMeasure ℝ}
    [NullSingletonClass μ.toMeasure] [NullSingletonClass ν.toMeasure]
    (hVμ : Integrable V μ.toMeasure) (hVν : Integrable V ν.toMeasure)
    (hμμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure))
    (hνν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.toMeasure.prod ν.toMeasure))
    (hμν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod ν.toMeasure))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∫ x, V x ∂μ.toMeasure - ∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod μ.toMeasure ≤
      (1 - t) * ∫ x, V x ∂μ.toMeasure + t * ∫ x, V x ∂ν.toMeasure -
        ((1 - t) ^ 2 * (∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod μ.toMeasure) +
          2 * (1 - t) * t * (∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod ν.toMeasure) +
            t ^ 2 * ∫ z, Real.log |z.1 - z.2| ∂ν.toMeasure.prod ν.toMeasure) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = 1 - t :=
    ⟨(1 - t).toNNReal, Real.coe_toNNReal _ (by linarith)⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal _ ht₀⟩
  let m : Measure ℝ := r • μ.toMeasure + s • ν.toMeasure
  have hrs : (r : ℝ≥0∞) + s = 1 := by
    rw [← ENNReal.coe_add, ENNReal.coe_eq_one]
    exact NNReal.eq (by rw [NNReal.coe_add, hr, hs, NNReal.coe_one]; ring)
  have : IsProbabilityMeasure m := ⟨by simp [m, hrs]⟩
  let ρ : ProbabilityMeasure ℝ := ⟨m, inferInstance⟩
  have hρ : ρ.toMeasure = m := rfl
  have : NullSingletonClass ρ.toMeasure := ⟨fun x ↦ by simp [hρ, m]⟩
  have hVm : Integrable V m := hVμ.smul_measure_nnreal.add_measure hVν.smul_measure_nnreal
  have hint := integrable_log_abs_sub_smul_add_smul_prod hμμ hνν hμν r s
  have hne (κ : ProbabilityMeasure ℝ) [NullSingletonClass κ.toMeasure] :
      ∀ᵐ z ∂(κ.prod κ).toMeasure, z.1 ≠ z.2 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (measure_eq_zero_iff_ae_notMem.mp
      (Measure.prod_graph_eq_zero (ν := κ.toMeasure) measurable_id)).mono fun _ hz h ↦ hz h.symm
  -- The energy of `μ`.
  have hEμ := logarithmicEnergy_eq_integral_sub μ ha hVμ
    (by rwa [ProbabilityMeasure.toMeasure_prod]) (hne μ)
  rw [ProbabilityMeasure.toMeasure_prod] at hEμ
  -- The energy of the mixture `ρ`, from its potential term and its quadratic logarithmic term.
  have hVρ : ∫ x, V x ∂ρ.toMeasure = r * ∫ x, V x ∂μ.toMeasure + s * ∫ x, V x ∂ν.toMeasure := by
    rw [hρ, integral_add_measure hVμ.smul_measure_nnreal hVν.smul_measure_nnreal]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hEρ := logarithmicEnergy_eq_integral_sub ρ ha hVm
    (by rw [ProbabilityMeasure.toMeasure_prod]; exact hint) (hne ρ)
  rw [ProbabilityMeasure.toMeasure_prod, hVρ, hρ,
    integral_log_abs_sub_smul_add_smul_prod hμμ hνν hμν r s] at hEρ
  -- Minimality compares the two energies.
  have hle := hmin (mem_univ ρ)
  rw [mem_ofPred_eq, hEμ, hEρ, EReal.coe_le_coe_iff, hr, hs] at hle
  exact hle

/-- **The first-order condition for a logarithmic energy minimizer.** Let `μ` minimize the
weighted logarithmic energy, with `V` integrable against `μ`. Then every probability measure `ν`
of finite energy, with `V` integrable against `ν` and the pair logarithm integrable against
`ν ⊗ μ`, integrates the effective potential of `μ` to at least its integral against `μ`. -/
theorem integral_logarithmicEffectivePotential_le_of_isMinOn {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hmin : IsMinOn (logarithmicEnergy V) univ μ) (hVμ : Integrable V μ.toMeasure)
    {ν : ProbabilityMeasure ℝ} (hν : logarithmicEnergy V ν ≠ ⊤) (hVν : Integrable V ν.toMeasure)
    (hνμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.toMeasure.prod μ.toMeasure)) :
    ∫ x, logarithmicEffectivePotential V μ x ∂μ.toMeasure ≤
      ∫ x, logarithmicEffectivePotential V μ x ∂ν.toMeasure := by
  have hμ : logarithmicEnergy V μ ≠ ⊤ := ne_top_of_le_ne_top hν (hmin (mem_univ ν))
  have hμμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hμ
  have hνν := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVν hν
  rw [ProbabilityMeasure.toMeasure_prod] at hμμ hνν
  have := nullSingletonClass_of_logarithmicEnergy_ne_top hμ
  have := nullSingletonClass_of_logarithmicEnergy_ne_top hν
  have hμν := integrable_log_abs_sub_prod_swap_iff.1 hνμ
  rw [integral_logarithmicEffectivePotential hVμ hμμ,
    integral_logarithmicEffectivePotential hVν hνμ,
    integral_log_abs_sub_prod_swap (μ := μ.toMeasure) (ν := ν.toMeasure)]
  set Sμμ := ∫ z : ℝ × ℝ, Real.log |z.1 - z.2| ∂μ.toMeasure.prod μ.toMeasure
  set Sμν := ∫ z : ℝ × ℝ, Real.log |z.1 - z.2| ∂μ.toMeasure.prod ν.toMeasure
  set Sνν := ∫ z : ℝ × ℝ, Real.log |z.1 - z.2| ∂ν.toMeasure.prod ν.toMeasure
  set D := (∫ x, V x ∂ν.toMeasure - 2 * Sμν) - (∫ x, V x ∂μ.toMeasure - 2 * Sμμ)
  set K := 2 * Sμν - Sμμ - Sνν
  -- The energy of `(1 - t) μ + t ν` exceeds that of `μ` by `t D + t² K`; let `t` tend to `0`.
  have hlim : Tendsto (fun t : ℝ ↦ D + t * K) (𝓝[>] 0) (𝓝 D) := by
    have hc : Continuous fun t : ℝ ↦ D + t * K := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ D + t * K := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hle := le_of_isMinOn_mixture ha hmin hVμ hVν hμμ hνν hμν ht.1.le ht.2.le
    exact (mul_nonneg_iff_of_pos_left ht.1).mp (by linear_combination hle)
  have hD := ge_of_tendsto hlim hev
  linarith

/-- Conditioning a minimizer `μ` on a set `s` of positive measure gives an admissible
competitor, so the average of the effective potential over `s` is at least its `μ`-integral. -/
private theorem measureReal_mul_le_setIntegral_of_isMinOn {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hmin : IsMinOn (logarithmicEnergy V) univ μ) (hμ : logarithmicEnergy V μ ≠ ⊤)
    (hVμ : Integrable V μ.toMeasure) {s : Set ℝ} (h0 : μ.toMeasure s ≠ 0) :
    μ.toMeasure.real s * ∫ y, logarithmicEffectivePotential V μ y ∂μ.toMeasure ≤
      ∫ x in s, logarithmicEffectivePotential V μ x ∂μ.toMeasure := by
  have hμμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hμ
  rw [ProbabilityMeasure.toMeasure_prod] at hμμ
  have := nullSingletonClass_of_logarithmicEnergy_ne_top hμ
  let ν : ProbabilityMeasure ℝ :=
    ⟨ProbabilityTheory.cond μ.toMeasure s, ProbabilityTheory.cond_isProbabilityMeasure h0⟩
  have hνdef : ν.toMeasure = (μ.toMeasure s)⁻¹ • μ.toMeasure.restrict s := rfl
  have hc : (μ.toMeasure s)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h0
  have hVν : Integrable V ν.toMeasure := by
    rw [hνdef]
    exact hVμ.restrict.smul_measure hc
  have hνν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|)
      (ν.toMeasure.prod ν.toMeasure) := by
    rw [hνdef, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict]
    exact (hμμ.restrict.smul_measure hc).smul_measure hc
  have hνμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|)
      (ν.toMeasure.prod μ.toMeasure) := by
    rw [hνdef, Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ]
    exact hμμ.restrict.smul_measure hc
  have : NullSingletonClass ν.toMeasure :=
    ⟨fun x ↦ by
      rw [hνdef]
      simp [Measure.restrict_apply (measurableSet_singleton x),
        measure_mono_null inter_subset_left (measure_singleton x)]⟩
  have key := integral_logarithmicEffectivePotential_le_of_isMinOn ha hmin hVμ
    (logarithmicEnergy_ne_top_of_integrable ha hVν hνν) hVν hνμ
  rw [hνdef, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at key
  exact (le_inv_mul_iff₀ (ENNReal.toReal_pos h0 (measure_ne_top _ s))).mp key

/-- **The effective potential of a minimizer is constant almost everywhere for it.** Let `μ`
minimize the weighted logarithmic energy, with finite energy and `V` integrable against `μ`, and
let the energy kernel be bounded below. Then the effective potential of `μ` equals its
`μ`-integral for `μ`-almost every point. -/
theorem ae_logarithmicEffectivePotential_eq_of_isMinOn {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hmin : IsMinOn (logarithmicEnergy V) univ μ) (hμ : logarithmicEnergy V μ ≠ ⊤)
    (hVμ : Integrable V μ.toMeasure) :
    ∀ᵐ x ∂μ.toMeasure, logarithmicEffectivePotential V μ x =
      ∫ y, logarithmicEffectivePotential V μ y ∂μ.toMeasure := by
  set C := ∫ y, logarithmicEffectivePotential V μ y ∂μ.toMeasure
  have hμμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hμ
  rw [ProbabilityMeasure.toMeasure_prod] at hμμ
  have hf := integrable_logarithmicEffectivePotential hVμ hμμ
  have hle : (fun _ ↦ C) ≤ᵐ[μ.toMeasure] logarithmicEffectivePotential V μ := by
    refine ae_le_of_forall_setIntegral_le (integrable_const C) hf fun s _ _ ↦ ?_
    rcases eq_or_ne (μ.toMeasure s) 0 with h0 | h0
    · simp [Measure.restrict_eq_zero.mpr h0]
    rw [setIntegral_const, smul_eq_mul]
    exact measureReal_mul_le_setIntegral_of_isMinOn ha hmin hμ hVμ h0
  -- An a.e. lower bound with the same integral is an a.e. equality.
  exact ((integral_eq_iff_of_ae_le (integrable_const C) hf hle).mp (by simp [C])).symm

/-- The uniform law on a nondegenerate closed interval is an admissible competitor for a
minimizer `μ` of a continuous confining potential: it integrates the effective potential of `μ`,
to at least the `μ`-integral. -/
private theorem integral_le_integral_cond_volume_Icc_of_isMinOn {b : ℝ} (hV : Continuous V)
    (hb : ∀ x, b ≤ logarithmicConfinement V x)
    (hmin : IsMinOn (logarithmicEnergy V) univ μ) (hμ : logarithmicEnergy V μ ≠ ⊤)
    (hVμ : Integrable V μ.toMeasure) {l u : ℝ} (hlu : l < u) :
    Integrable (logarithmicEffectivePotential V μ) (ProbabilityTheory.cond volume (Icc l u)) ∧
      ∫ y, logarithmicEffectivePotential V μ y ∂μ.toMeasure ≤
        ∫ y, logarithmicEffectivePotential V μ y ∂ProbabilityTheory.cond volume (Icc l u) := by
  set I := Icc l u
  have hI0 : volume I ≠ 0 := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hItop : volume I ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  let ν : ProbabilityMeasure ℝ :=
    ⟨ProbabilityTheory.cond volume I,
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite hI0 hItop⟩
  have hνdef : ν.toMeasure = (volume I)⁻¹ • volume.restrict I := rfl
  have hc : (volume I)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hI0
  have hVν : Integrable V ν.toMeasure := by
    rw [hνdef]
    exact (hV.continuousOn.integrableOn_compact isCompact_Icc).smul_measure hc
  have hνν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|)
      (ν.toMeasure.prod ν.toMeasure) := by
    rw [hνdef, Measure.prod_smul_left, Measure.prod_smul_right]
    exact ((integrable_log_abs_sub_restrict_Icc_prod _ _ _ _).smul_measure hc).smul_measure hc
  have : NullSingletonClass ν.toMeasure :=
    ⟨fun y ↦ by
      rw [hνdef]
      simp [Measure.restrict_apply (measurableSet_singleton y),
        measure_mono_null inter_subset_left (measure_singleton y)]⟩
  have ha := coe_two_mul_le_logarithmicEnergyKernel hb
  -- The logarithmic moments of `ν` and `μ` give the mixed integrability.
  have hμlog : Integrable (fun y ↦ Real.log (1 + |y|)) μ.toMeasure :=
    ((hVμ.div_const 2).sub (integrable_logarithmicConfinement_of_logarithmicEnergy_ne_top
      hV.measurable hb hμ)).congr (Eventually.of_forall fun y ↦ by
        simp [logarithmicConfinement_def])
  have hνlog : Integrable (fun y ↦ Real.log (1 + |y|)) ν.toMeasure := by
    rw [hνdef]
    exact (((continuous_const.add continuous_abs).log fun y ↦
      (add_pos_of_pos_of_nonneg one_pos (abs_nonneg y)).ne').continuousOn
      |>.integrableOn_compact isCompact_Icc).smul_measure hc
  have hνle : ν.toMeasure ≤ (volume I)⁻¹ • volume := by
    rw [hνdef]
    refine Measure.le_iff'.2 fun A ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self
  have hνμ := Measure.integrable_log_abs_sub_prod_of_le_smul_volume hc hνle hνlog hμlog
  exact ⟨integrable_logarithmicEffectivePotential hVν hνμ,
    integral_logarithmicEffectivePotential_le_of_isMinOn ha hmin hVμ
      (logarithmicEnergy_ne_top_of_integrable ha hVν hνν) hVν hνμ⟩

/-- **The effective potential of a minimizer at its points of continuity.** Let `V` be
continuous with confinement bounded below by `b`, and let `μ` minimize the weighted logarithmic
energy, with finite energy and `V` integrable against `μ`. At every point where the effective
potential of `μ` is continuous, it is at least its `μ`-integral. -/
theorem integral_logarithmicEffectivePotential_le_of_continuousAt {b : ℝ} (hV : Continuous V)
    (hb : ∀ x, b ≤ logarithmicConfinement V x)
    (hmin : IsMinOn (logarithmicEnergy V) univ μ) (hμ : logarithmicEnergy V μ ≠ ⊤)
    (hVμ : Integrable V μ.toMeasure) {x : ℝ}
    (hx : ContinuousAt (logarithmicEffectivePotential V μ) x) :
    ∫ y, logarithmicEffectivePotential V μ y ∂μ.toMeasure ≤
      logarithmicEffectivePotential V μ x := by
  set f := logarithmicEffectivePotential V μ
  set C := ∫ y, f y ∂μ.toMeasure
  by_contra! hlt
  -- The effective potential stays below the midpoint of `f x` and `C` near `x`.
  obtain ⟨h, hh, hI⟩ : ∃ h > 0, ∀ y ∈ Icc (x - h) (x + h), f y < (f x + C) / 2 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (hx.eventually (gt_mem_nhds (show f x < (f x + C) / 2 by linarith)))
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  -- So the uniform law on `[x - h, x + h]` integrates `f` to at most the midpoint.
  obtain ⟨hint, key⟩ := integral_le_integral_cond_volume_Icc_of_isMinOn hV hb hmin hμ hVμ
    (show x - h < x + h by linarith)
  have hup : ∫ y, f y ∂ProbabilityTheory.cond volume (Icc (x - h) (x + h)) ≤ (f x + C) / 2 := by
    have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Icc (x - h) (x + h))) :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hae : ∀ᵐ y ∂ProbabilityTheory.cond volume (Icc (x - h) (x + h)), f y ≤ (f x + C) / 2 :=
      (ProbabilityTheory.ae_cond_mem measurableSet_Icc).mono fun y hy ↦ (hI y hy).le
    simpa using integral_mono_ae hint (integrable_const _) hae
  linarith

/-- **The effective potential of a minimizer is continuous off its support**, at every point
where `V` is continuous, provided the minimizer integrates `log (1 + |y|)`. -/
theorem continuousAt_logarithmicEffectivePotential_of_notMem_support {x : ℝ}
    (hVx : ContinuousAt V x) (hμlog : Integrable (fun y ↦ Real.log (1 + |y|)) μ.toMeasure)
    (hx : x ∉ μ.toMeasure.support) :
    ContinuousAt (logarithmicEffectivePotential V μ) x := by
  obtain ⟨U, hU, hμU⟩ := Measure.notMem_support_iff_exists.mp hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  have hfar : ∀ᵐ y ∂μ.toMeasure, ε ≤ |x - y| := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_mono_null hεU hμU)] with y hy
    rwa [Metric.mem_ball, Real.dist_eq, not_lt, abs_sub_comm] at hy
  -- Near `x`, the kernel `log |z - y|` is dominated by an integrable function of `y`.
  have hg : ContinuousAt (fun z ↦ ∫ y, Real.log |z - y| ∂μ.toMeasure) x := by
    refine continuousAt_of_dominated (bound := fun y ↦
      (|Real.log (ε / 2)| + Real.log (1 + |x| + ε)) + Real.log (1 + |y|)) ?_ ?_
      ((integrable_const _).add hμlog) ?_
    · exact Eventually.of_forall fun z ↦
        (by fun_prop : Measurable fun y : ℝ ↦ Real.log |z - y|).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x (half_pos hε)] with z hz
      filter_upwards [hfar] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hz
      have h₁ : ε / 2 ≤ |z - y| := by
        have := abs_sub_le x z y
        rw [abs_sub_comm x z] at this
        linarith
      have h₂ : |z - y| ≤ (1 + |x| + ε) * (1 + |y|) := by
        have := abs_sub z y
        have := abs_sub_abs_le_abs_sub z x
        nlinarith [abs_nonneg x, abs_nonneg y]
      have hl₁ := Real.log_le_log (half_pos hε) h₁
      have hl₂ := Real.log_le_log (lt_of_lt_of_le (half_pos hε) h₁) h₂
      rw [Real.log_mul (by positivity) (by positivity)] at hl₂
      have hx₀ : 0 ≤ Real.log (1 + |x| + ε) := Real.log_nonneg (by linarith [abs_nonneg x])
      have hy₀ : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (ε / 2))]
      · linarith [abs_nonneg (Real.log (ε / 2))]
    · filter_upwards [hfar] with y hy
      have hxy : |x - y| ≠ 0 := by linarith
      exact (by fun_prop : Continuous fun z : ℝ ↦ |z - y|).continuousAt.log hxy
  rw [funext (logarithmicEffectivePotential_def V μ)]
  exact hVx.sub (hg.const_mul 2)

/-- **The effective potential of a minimizer off its support** (AGZ (2.6.10)). Let `V` be
continuous with confinement bounded below by `b`, and let `μ` minimize the weighted logarithmic
energy, with finite energy and `V` integrable against `μ`. Outside the support of `μ`, the
effective potential of `μ` is at least its `μ`-integral. -/
theorem integral_logarithmicEffectivePotential_le_of_notMem_support {b : ℝ} (hV : Continuous V)
    (hb : ∀ x, b ≤ logarithmicConfinement V x)
    (hmin : IsMinOn (logarithmicEnergy V) univ μ) (hμ : logarithmicEnergy V μ ≠ ⊤)
    (hVμ : Integrable V μ.toMeasure) {x : ℝ} (hx : x ∉ μ.toMeasure.support) :
    ∫ y, logarithmicEffectivePotential V μ y ∂μ.toMeasure ≤
      logarithmicEffectivePotential V μ x := by
  have hμlog : Integrable (fun y ↦ Real.log (1 + |y|)) μ.toMeasure :=
    ((hVμ.div_const 2).sub (integrable_logarithmicConfinement_of_logarithmicEnergy_ne_top
      hV.measurable hb hμ)).congr (Eventually.of_forall fun y ↦ by
        simp [logarithmicConfinement_def])
  exact integral_logarithmicEffectivePotential_le_of_continuousAt hV hb hmin hμ hVμ
    (continuousAt_logarithmicEffectivePotential_of_notMem_support hV.continuousAt hμlog hx)

end TauCeti.Probability
