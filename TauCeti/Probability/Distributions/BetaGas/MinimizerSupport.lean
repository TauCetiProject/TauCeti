/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import TauCeti.Probability.ConditionalProbability

/-!
# Compact support of logarithmic energy minimizers

Let `V` be a measurable potential and `f x = V x / 2 - log (1 + |x|)` the confinement term of
the weighted logarithmic energy, with a real floor `b ≤ f`. A global minimizer `μ` of the energy
satisfies `f x + b ≤ E_V(μ)` for `μ`-almost every `x`. For a lower semicontinuous (hence
measurable) potential the support of `μ` therefore lies in the closed sublevel set
`{x | f x + b ≤ E_V(μ)}`. The minimal energy is finite
(`TauCeti.Probability.logarithmicEnergy_lt_top_of_isMinOn`). So when `f` also tends to infinity
at infinity, `μ` is concentrated on a compact set, and every minimizer for such a measurable
potential has compact support.

## Main results

* `TauCeti.Probability.ae_coe_logarithmicConfinement_add_le_of_isMinOn`: the confinement bound
  holds almost everywhere for a minimizer, for a measurable potential.
* `TauCeti.Probability.support_subset_of_isMinOn_logarithmicEnergy`: the support of a minimizer
  for a lower semicontinuous potential lies in a sublevel set of the confinement term.
* `TauCeti.Probability.isCompact_support_of_isMinOn_logarithmicEnergy`: a minimizer for a
  measurable confining potential with a real confinement floor has compact support.
* `TauCeti.Probability.isCompact_support_of_isMinOn_logarithmicEnergy_of_lowerSemicontinuous`:
  the lower semicontinuous case, where the floor is automatic.

## Implementation notes

Fix `M` and the sublevel set `A = {x | f x ≤ M}`, and write `p = μ A`. Let `I` be the integral
against `μ ⊗ μ` of the kernel shifted down by `2 b`, so that `E_V(μ) = I + 2 b`. Off `A × A` the
shifted kernel is at least `M - b`. On `A × A` its integral is at least `p² I`: for `p = 0` this
is trivial, and for `p > 0` the normalized restriction `ν = μ[|A]` is a probability measure, the
integral over `A × A` is `p²` times the integral against `ν ⊗ ν`, and the latter is at least `I`
by minimality. Hence `I ≥ p² I + (1 - p²) (M - b)`, which for `p < 1` forces `I ≥ M - b`, that
is `E_V(μ) ≥ M + b`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
  §2.6.1 and Lemma 2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ}

/-- Minimality against the normalized restriction `μ[|A]`: the shifted energy integral of a
minimizer `μ` over `A × A` is at least `μ(A)²` times its shifted energy integral. -/
private theorem mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) (A : Set ℝ) :
    μ.toMeasure A * μ.toMeasure A *
        ∫⁻ z, (logarithmicEnergyKernel V z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure ≤
      ∫⁻ z in A ×ˢ A,
        (logarithmicEnergyKernel V z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
  set p := μ.toMeasure A
  set g : ℝ × ℝ → ℝ≥0∞ := fun z ↦ (logarithmicEnergyKernel V z - (a : EReal)).toENNReal
  rcases eq_or_ne p 0 with hp0 | hp0
  · simp [hp0]
  let ν : ProbabilityMeasure ℝ := ⟨μ.toMeasure[|A], cond_isProbabilityMeasure hp0⟩
  have hle : ∫⁻ z, g z ∂(μ.prod μ).toMeasure ≤ ∫⁻ z, g z ∂(ν.prod ν).toMeasure := by
    have h := isMinOn_iff.mp hμ ν (mem_univ ν)
    rw [logarithmicEnergy_eq_lintegral_sub_add μ ha,
      logarithmicEnergy_eq_lintegral_sub_add ν ha] at h
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp
      ((EReal.addLECancellable_coe _).add_le_add_iff_right.mp h)
  have hprod : (ν.prod ν).toMeasure = p⁻¹ • p⁻¹ • (μ.prod μ).toMeasure.restrict (A ×ˢ A) := by
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.coe_mk, cond_prod_cond, Measure.prod_restrict]
  rw [hprod, lintegral_smul_measure, lintegral_smul_measure] at hle
  calc p * p * ∫⁻ z, g z ∂(μ.prod μ).toMeasure
      ≤ p * p * (p⁻¹ * (p⁻¹ * ∫⁻ z in A ×ˢ A, g z ∂(μ.prod μ).toMeasure)) := by
        gcongr
        simpa only [smul_eq_mul] using hle
    _ = (p * p⁻¹) * ((p * p⁻¹) * ∫⁻ z in A ×ˢ A, g z ∂(μ.prod μ).toMeasure) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hp0 (measure_ne_top _ _), one_mul, one_mul]

/-- Off the square of the sublevel set `A = {x | f x ≤ M}` of the confinement term, the kernel
shifted down by `2 b` is at least `M - b`, so its integral there is at least
`(M - b) (1 - μ(A)²)`. -/
private theorem ofReal_mul_le_setLIntegral_compl_prod (hV : Measurable V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) (μ : ProbabilityMeasure ℝ) (M : ℝ) :
    ENNReal.ofReal (M - b) * (1 - μ.toMeasure {x | logarithmicConfinement V x ≤ M} *
        μ.toMeasure {x | logarithmicConfinement V x ≤ M}) ≤
      ∫⁻ z in ({x | logarithmicConfinement V x ≤ M} ×ˢ {x | logarithmicConfinement V x ≤ M})ᶜ,
        (logarithmicEnergyKernel V z - ((2 * b : ℝ) : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
  set A := {x | logarithmicConfinement V x ≤ M}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_logarithmicConfinement hV) measurable_const
  have hmeas : (μ.prod μ).toMeasure (A ×ˢ A)ᶜ = 1 - μ.toMeasure A * μ.toMeasure A := by
    rw [prob_compl_eq_one_sub (hA.prod hA), ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
  rw [← hmeas, ← setLIntegral_const]
  refine setLIntegral_mono' (hA.prod hA).compl fun ⟨x, y⟩ hz ↦ ?_
  simp only [mem_compl_iff, mem_prod, A, mem_ofPred_eq, not_and_or, not_le] at hz
  rw [← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_le_toENNReal
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
  refine le_trans ?_ (coe_logarithmicConfinement_add_le_kernel V (x, y))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rcases hz with hx | hy
  · linarith [hb y]
  · linarith [hb x]

/-- A minimizer of the weighted logarithmic energy gives no mass to the region where the
confinement term exceeds `M`, as soon as its energy is below `M + b`. -/
private theorem measure_lt_logarithmicConfinement_eq_zero_of_isMinOn (hV : Measurable V)
    {b : ℝ} (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) {M : ℝ}
    (hM : logarithmicEnergy V μ < ((M + b : ℝ) : EReal)) :
    μ.toMeasure {x | M < logarithmicConfinement V x} = 0 := by
  set A := {x | logarithmicConfinement V x ≤ M}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_logarithmicConfinement hV) measurable_const
  have hcompl : {x | M < logarithmicConfinement V x} = Aᶜ := by
    ext x
    simp [A]
  rw [hcompl]
  by_contra hne
  set p := μ.toMeasure A
  have hp1 : p < 1 := lt_of_le_of_ne prob_le_one fun h ↦ hne ((prob_compl_eq_zero_iff hA).2 h)
  have ha := coe_two_mul_le_logarithmicEnergyKernel hb
  set g : ℝ × ℝ → ℝ≥0∞ :=
    fun z ↦ (logarithmicEnergyKernel V z - ((2 * b : ℝ) : EReal)).toENNReal
  set I := ∫⁻ z, g z ∂(μ.prod μ).toMeasure
  -- The two parts of the integral force `I ≥ M - b`.
  have hIm : ENNReal.ofReal (M - b) ≤ I := by
    by_contra! hlt
    have hpp : p * p ≤ 1 := mul_le_one' prob_le_one prob_le_one
    have hq : 1 - p * p ≠ 0 :=
      (tsub_pos_of_lt ((mul_le_of_le_one_right' prob_le_one).trans_lt hp1)).ne'
    have h1 : I = p * p * I + I * (1 - p * p) := by
      rw [mul_comm I, ← add_mul, add_tsub_cancel_of_le hpp, one_mul]
    have h2 : I * (1 - p * p) < ENNReal.ofReal (M - b) * (1 - p * p) :=
      ENNReal.mul_lt_mul_left hq (ENNReal.sub_ne_top ENNReal.one_ne_top) hlt
    have h3 : p * p * I + ENNReal.ofReal (M - b) * (1 - p * p) ≤ I :=
      (add_le_add (mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn ha hμ A)
        (ofReal_mul_le_setLIntegral_compl_prod hV hb μ M)).trans
        (lintegral_add_compl g (hA.prod hA)).le
    have hptop : p ≠ ⊤ := measure_ne_top _ _
    have h4 := ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hptop hptop) hlt.ne_top) h2
    rw [← h1] at h4
    exact (h4.trans_le h3).false
  apply hM.not_ge
  rw [logarithmicEnergy_eq_lintegral_sub_add μ ha]
  calc ((M + b : ℝ) : EReal) = ((M - b : ℝ) : EReal) + ((2 * b : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
    _ ≤ (ENNReal.ofReal (M - b) : EReal) + ((2 * b : ℝ) : EReal) := by
        gcongr
        rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]
        exact le_max_left _ _
    _ ≤ (I : EReal) + ((2 * b : ℝ) : EReal) := by
        gcongr
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hIm

/-- **Confinement bound for energy minimizers.** If `V` is measurable and `b` is a real floor for
the confinement term `f x = V x / 2 - log (1 + |x|)`, then a global minimizer `μ` of the weighted
logarithmic energy satisfies `f x + b ≤ E_V(μ)` for `μ`-almost every `x`. -/
theorem ae_coe_logarithmicConfinement_add_le_of_isMinOn (hV : Measurable V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    ∀ᵐ x ∂μ.toMeasure,
      ((logarithmicConfinement V x + b : ℝ) : EReal) ≤ logarithmicEnergy V μ := by
  by_cases htop : logarithmicEnergy V μ = ⊤
  · exact .of_forall fun _ ↦ htop ▸ le_top
  set c := (logarithmicEnergy V μ).toReal
  have hc : (c : EReal) = logarithmicEnergy V μ := coe_toReal_logarithmicEnergy htop
  -- Every threshold `d > c - b` bounds `f` almost everywhere, via the midpoint of `c - b` and `d`.
  have hle : ∀ᵐ x ∂μ.toMeasure, logarithmicConfinement V x ≤ c - b := by
    refine eventually_le_const_iff_forall_gt_eventually_lt_const.mpr fun d hd ↦ ?_
    have hM : logarithmicEnergy V μ < (((c - b + d) / 2 + b : ℝ) : EReal) := by
      rw [← hc, EReal.coe_lt_coe_iff]
      linarith
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (measure_lt_logarithmicConfinement_eq_zero_of_isMinOn hV hb hμ hM)] with x hx
    simp only [not_lt] at hx
    linarith
  filter_upwards [hle] with x hx
  rw [← hc, EReal.coe_le_coe_iff]
  linarith

/-- **The support of an energy minimizer lies in a confinement sublevel set.** For a lower
semicontinuous potential and a real floor `b` for the confinement term `f`, the support of a
global minimizer `μ` of the weighted logarithmic energy lies in the closed set
`{x | f x + b ≤ E_V(μ)}`. -/
theorem support_subset_of_isMinOn_logarithmicEnergy (hV : LowerSemicontinuous V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    μ.toMeasure.support ⊆
      {x | ((logarithmicConfinement V x + b : ℝ) : EReal) ≤ logarithmicEnergy V μ} := by
  have hlsc : LowerSemicontinuous fun x ↦ ((logarithmicConfinement V x + b : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      ((lowerSemicontinuous_logarithmicConfinement hV).add lowerSemicontinuous_const)
      EReal.coe_strictMono.monotone
  exact Measure.support_subset_of_isClosed (hlsc.isClosed_preimage _)
    (ae_coe_logarithmicConfinement_add_le_of_isMinOn hV.measurable hb hμ)

/-- **Energy minimizers have compact support** (compare AGZ Lemma 2.6.2). For a measurable
potential whose confinement term has a real floor and tends to infinity at infinity, a global
minimizer of the weighted logarithmic energy has compact support. -/
theorem isCompact_support_of_isMinOn_logarithmicEnergy (hV : Measurable V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    {μ : ProbabilityMeasure ℝ} (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    IsCompact μ.toMeasure.support := by
  set c := (logarithmicEnergy V μ).toReal
  have hc : (c : EReal) = logarithmicEnergy V μ :=
    coe_toReal_logarithmicEnergy (logarithmicEnergy_lt_top_of_isMinOn hV hμ).ne
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (hconf.eventually_gt_atTop (c - b))
  refine hK.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hK.isClosed ?_)
  filter_upwards [ae_coe_logarithmicConfinement_add_le_of_isMinOn hV hb hμ] with x hx
  by_contra hxK
  have hlt : c - b < logarithmicConfinement V x := hKs hxK
  rw [← hc, EReal.coe_le_coe_iff] at hx
  linarith

/-- Energy minimizers for a lower semicontinuous potential whose confinement term tends to
infinity at infinity have compact support. Such a confinement term has a real floor
(`TauCeti.Probability.bddBelow_range_logarithmicConfinement`). -/
theorem isCompact_support_of_isMinOn_logarithmicEnergy_of_lowerSemicontinuous
    (hV : LowerSemicontinuous V) (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    {μ : ProbabilityMeasure ℝ} (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    IsCompact μ.toMeasure.support := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV hconf
  exact isCompact_support_of_isMinOn_logarithmicEnergy hV.measurable
    (fun x ↦ hb (mem_range_self x)) hconf hμ

end TauCeti.Probability
