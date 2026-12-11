/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.OptimalProposal
public import TauCeti.InformationTheory.ChiSquaredDivergence.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Exact excess second moment and uniqueness of the optimal importance proposal

For a signed observable with positive finite absolute first moment, its importance-weighted
observable has second moment equal to the Kahn–Marshall bound times one plus the chi-squared
divergence of the optimal proposal from the sampling law. The sampling law is therefore
uniquely determined by attainment, including when the observable vanishes on part of the target.
Among proposals dominating the whole target the same bound is always an infimum. For positive
first absolute moment it is attained exactly when the observable is nonzero almost everywhere.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {p q : Measure α} [SigmaFinite p] [IsProbabilityMeasure q]
  {f : α → ℝ}

/-- The excess factor in the Kahn–Marshall second moment is one plus the chi-squared
divergence of the optimal proposal from the actual proposal. This also covers infinite
second moment and only requires support on the target weighted by `‖f‖`. -/
theorem lintegral_mul_isWeight_sq_eq_one_add_chiSqDiv (hf : AEMeasurable f p)
    (hs : p.withDensity (‖f ·‖ₑ) ≪ q) (h0 : ∫⁻ x, ‖f x‖ₑ ∂p ≠ 0) (ht : ∫⁻ x, ‖f x‖ₑ ∂p ≠ ∞) :
    ∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q =
      (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2 * (1 + chiSqDiv (optimalProposal p f) q) := by
  let c := ∫⁻ x, ‖f x‖ₑ ∂p
  let μ := p.withDensity (‖f ·‖ₑ)
  have hc : μ Set.univ = c := by simp [μ, c, withDensity_apply]
  have : IsFiniteMeasure μ := ⟨hc.trans_lt (lt_top_iff_ne_top.mpr ht)⟩
  have := isProbabilityMeasure_optimalProposal h0 ht
  have hac : optimalProposal p f ≪ q := by
    rw [optimalProposal_eq_smul_withDensity]
    exact hs.smul_left _
  have hr := rnDeriv_smul_left_of_ne_top' μ q (ENNReal.inv_ne_top.mpr h0)
  let g := hf.mk f
  have hfg : f =ᵐ[p] g := hf.ae_eq_mk
  have hμ : μ = p.withDensity (‖g ·‖ₑ) := withDensity_congr_ae (hfg.fun_comp (‖·‖ₑ))
  have hfg' : ∀ᵐ x ∂q, p.rnDeriv q x ≠ 0 → f x = g x :=
    (ae_withDensity_iff (measurable_rnDeriv p q)).mp (ae_mono (withDensity_rnDeriv_le p q) hfg)
  have hm := rnDeriv_withDensity_left (μ := p) (ν := q) hf.measurable_mk.eNorm.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ eNorm_ne_top)
  have hweight : (fun x ↦ ‖f x * isWeight p q x‖ₑ) =ᵐ[q]
      fun x ↦ c * (optimalProposal p f).rnDeriv q x := by
    filter_upwards [hr, hm, hfg', eNorm_isWeight_ae_eq (p := p) (q := q)] with x hx hy hrep hw
    rw [optimalProposal_eq_smul_withDensity, hx, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 ht, one_mul, hμ, hy, eNorm_mul, hw]
    by_cases hz : p.rnDeriv q x = 0
    · simp [hz]
    · rw [hrep hz]
  rw [one_add_chiSqDiv_of_absolutelyContinuous hac, ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr_ae (hweight.mono fun x hx ↦ by
    dsimp only at hx ⊢
    rw [hx, mul_pow])

/-- For a positive finite absolute first moment, the unique probability proposal attaining
the optimal second moment is the normalized absolute-observable tilt of the target. -/
theorem lintegral_mul_isWeight_sq_eq_iff (hf : AEMeasurable f p)
    (hs : p.withDensity (‖f ·‖ₑ) ≪ q) (h0 : ∫⁻ x, ‖f x‖ₑ ∂p ≠ 0) (ht : ∫⁻ x, ‖f x‖ₑ ∂p ≠ ∞) :
    (∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q) = (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2 ↔
      optimalProposal p f = q := by
  have := isProbabilityMeasure_optimalProposal h0 ht
  rw [lintegral_mul_isWeight_sq_eq_one_add_chiSqDiv hf hs h0 ht, ← chiSqDiv_eq_zero_iff]
  set c := (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ h0
  have hc' : c ≠ ∞ := ENNReal.pow_ne_top ht
  constructor
  · intro h
    have hh := congrArg (c⁻¹ * ·) h
    simpa [← mul_assoc, ENNReal.inv_mul_cancel hc hc'] using hh
  · intro h
    simp [h]

end TauCeti

open MeasureTheory Measure ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {p : Measure α} {f : α → ℝ}

/-- The absolute first moment of an observable after assigning a fixed value at its zeros. -/
private theorem lintegral_enorm_fill_zero (hf : AEMeasurable f p) (d : ℝ) :
    (∫⁻ x, ‖if f x = 0 then d else f x‖ₑ ∂p) =
      (∫⁻ x, ‖f x‖ₑ ∂p) + ‖d‖ₑ * p {x | f x = 0} := by
  classical
  have hs : NullMeasurableSet {x | f x = 0} p :=
    hf.nullMeasurable (measurableSet_singleton 0)
  rw [← lintegral_indicator_const₀ hs, ← lintegral_add_left' hf.eNorm]
  apply lintegral_congr
  intro x
  by_cases hx : f x = 0 <;> simp [hx, Set.indicator]

/-- Replacing the zeros of an observable by a nonzero constant gives a probability proposal
dominating the entire target. Its second moment exceeds the limiting optimum only by the
product of the absolute fill value, the mass of the zero set and the first absolute moment. -/
theorem lintegral_mul_isWeight_sq_fill_zero [IsFiniteMeasure p] [NeZero p]
    (hf : Integrable f p) {d : ℝ} (hd : d ≠ 0) :
    let q := optimalProposal p (fun x ↦ if f x = 0 then d else f x)
    IsProbabilityMeasure q ∧ p ≪ q ∧
      (∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q) =
        ((∫⁻ x, ‖f x‖ₑ ∂p) + ‖d‖ₑ * p {x | f x = 0}) * (∫⁻ x, ‖f x‖ₑ ∂p) := by
  classical
  intro q
  let g := fun x ↦ if f x = 0 then d else f x
  let c := ∫⁻ x, ‖g x‖ₑ ∂p
  have htr : Measurable (fun t : ℝ ↦ if t = 0 then d else t) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have hg : AEMeasurable g p := htr.comp_aemeasurable hf.aemeasurable
  have hn (x) : g x ≠ 0 := by
    by_cases h : f x = 0 <;> simp [g, h, hd]
  have hmass : c = (∫⁻ x, ‖f x‖ₑ ∂p) + ‖d‖ₑ * p {x | f x = 0} :=
    lintegral_enorm_fill_zero hf.aemeasurable d
  have ht : c ≠ ∞ := by
    rw [hmass]
    exact ENNReal.add_ne_top.mpr ⟨hf.hasFiniteIntegral.ne,
      ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)⟩
  have hpos : c ≠ 0 := by
    intro hz
    have hz' := (lintegral_eq_zero_iff' hg.eNorm).mp hz
    obtain ⟨x, hx⟩ := hz'.exists
    exact hn x (by simpa using hx)
  have hqp : q ≪ p := by
    rw [show q = optimalProposal p g from rfl, optimalProposal_def]
    exact weighted_absolutelyContinuous
  have hpq : p ≪ q := (withDensity_absolutelyContinuous' hg.eNorm
    (ae_of_all _ fun x ↦ by simpa using hn x)).trans
      (withDensity_absolutelyContinuous_optimalProposal ht)
  refine ⟨isProbabilityMeasure_optimalProposal hpos ht, hpq, ?_⟩
  have : IsProbabilityMeasure q := isProbabilityMeasure_optimalProposal hpos ht
  have hfirst : ∫⁻ x, ‖f x * isWeight p q x‖ₑ ∂q = ∫⁻ x, ‖f x‖ₑ ∂p := by
    rw [← lintegral_rnDeriv_mul hpq (hf.aemeasurable.mono_ac hqp).eNorm]
    apply lintegral_congr_ae
    filter_upwards [rnDeriv_lt_top p q] with x hx
    rw [eNorm_mul, isWeight_def, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne, mul_comm]
  have hsq : ∀ᵐ x ∂q, ‖f x * isWeight p q x‖ₑ ^ 2 = c * ‖f x * isWeight p q x‖ₑ := by
    filter_upwards [isWeight_optimalProposal hg] with x hx
    by_cases hz : f x = 0
    · simp [hz]
    · have hval : ‖f x * isWeight p q x‖ₑ = c := by
        rw [hx, Real.eNorm_eq_ofReal_abs]
        simp only [hz, ite_false, abs_mul, abs_div, abs_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        rw [mul_div_cancel₀ _ (abs_ne_zero.2 hz), ENNReal.ofReal_toReal ht]
      rw [hval, pow_two]
  rw [lintegral_congr_ae hsq, lintegral_const_mul' c _ ht, hfirst, hmass]

/-- For nonzero finite targets the optimal second moment is the infimum even over probabilities
dominating the full target. Giving the zero set an arbitrarily small positive weight approaches
the bound from within this class. -/
theorem isGLB_lintegral_mul_isWeight_sq_absolutelyContinuous [IsFiniteMeasure p] [NeZero p]
    (hf : Integrable f p) :
    IsGLB {v : ℝ≥0∞ | ∃ q : Measure α, IsProbabilityMeasure q ∧ p ≪ q ∧
        (∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q) = v} ((∫⁻ x, ‖f x‖ₑ ∂p) ^ 2) := by
  classical
  let c := ∫⁻ x, ‖f x‖ₑ ∂p
  let s := p {x | f x = 0}
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, hq, hpq, rfl⟩
    exact sq_lintegral_le_lintegral_mul_isWeight_sq
      ((withDensity_absolutelyContinuous _ _).trans hpq)
  · intro l hl
    have hcont : Continuous fun d : ℝ ↦ (c + ‖d‖ₑ * s) * c := by
      exact (ENNReal.continuous_mul_const hf.hasFiniteIntegral.ne).comp
        (continuous_const.add
          ((ENNReal.continuous_mul_const (measure_ne_top _ _)).comp continuous_eNorm))
    have ht : Tendsto (fun d : ℝ ↦ (c + ‖d‖ₑ * s) * c) (𝓝[>] 0) (𝓝 (c ^ 2)) := by
      simpa only [eNorm_zero, zero_mul, add_zero, pow_two] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with d hd
    obtain ⟨hq, hpq, he⟩ := lintegral_mul_isWeight_sq_fill_zero hf (ne_of_gt hd)
    exact hl ⟨_, hq, hpq, he⟩

/-- Among probabilities dominating the entire target, the optimal second moment is attained
exactly when the target gives zero mass to the zero set of the observable. -/
theorem exists_absolutelyContinuous_lintegral_mul_isWeight_sq_eq_iff [IsFiniteMeasure p]
    (hf : Integrable f p) (h0 : (∫⁻ x, ‖f x‖ₑ ∂p) ≠ 0) :
    (∃ q : Measure α, IsProbabilityMeasure q ∧ p ≪ q ∧
      (∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q) = (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2) ↔
      p {x | f x = 0} = 0 := by
  have ht := hf.hasFiniteIntegral.ne
  constructor
  · rintro ⟨q, hq, hpq, he⟩
    have heq := (lintegral_mul_isWeight_sq_eq_iff hf.aemeasurable
      ((withDensity_absolutelyContinuous _ _).trans hpq) h0 ht).mp he
    have hz : ∀ᵐ x ∂optimalProposal p f, f x ≠ 0 := by
      simpa only [optimalProposal_def, nnNorm_ne_zero_iff] using
        ae_weighted_ne_zero hf.aemeasurable.nnNorm
    rw [heq] at hz
    simpa only [not_not] using ae_iff.mp (hpq.ae_le hz)
  · intro hz
    have hne : ∀ᵐ x ∂p, f x ≠ 0 := ae_iff.mpr (by simpa only [not_not] using hz)
    have hdom := withDensity_absolutelyContinuous' hf.aemeasurable.eNorm
      (hne.mono fun _ hx ↦ by simpa using hx)
    exact ⟨_, isProbabilityMeasure_optimalProposal h0 ht,
      hdom.trans (withDensity_absolutelyContinuous_optimalProposal ht),
      lintegral_mul_isWeight_optimalProposal_sq hf.aemeasurable ht⟩

end TauCeti
