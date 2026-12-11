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
