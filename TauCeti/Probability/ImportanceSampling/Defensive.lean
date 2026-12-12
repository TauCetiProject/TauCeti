/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.SelfNormalized
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Defensive importance sampling

A proposal dominating a positive multiple of the target bounds the self-normalized asymptotic
variance by its reciprocal times the target variance. The mixture with residual measure `r`
satisfies `a • p ≤ a • p + (1 - a) • r`. For positive weights a singular residual
attains the bound.
For positive weights and finite target variance, equality holds precisely when the weight
saturates its bound wherever the observable differs from its target mean.

See Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, Theorem 9.5,
after Hesterberg (1995).
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α]

private theorem rnDeriv_le_inv_of_nnreal_smul_le {p q : Measure α} [SigmaFinite q]
    {a : ℝ≥0} (hpq : a • p ≤ q) : ∀ᵐ x ∂q, p.rnDeriv q x ≤ (a : ℝ≥0∞)⁻¹ := by
  apply rnDeriv_le_inv_of_smul_le (μ := p) (ν := q) (c := a)
  rwa [Measure.coe_nnreal_smul]

/-- A proposal dominating a nonnegative fraction of the target bounds the self-normalized
asymptotic variance by the target variance divided by that fraction. -/
theorem snisAsymptoticVariance_le_div_of_smul_le {p q : Measure α} [SigmaFinite q]
    {a : ℝ≥0} (hpq : a • p ≤ q) {f : α → ℝ} (hf : AEMeasurable f q) :
    snisAsymptoticVariance p q f ≤ evariance f p / a := by
  simpa only [div_eq_mul_inv, mul_comm] using
    snisAsymptoticVariance_le_mul_of_rnDeriv_le (rnDeriv_le_inv_of_nnreal_smul_le hpq) hf

/-- Mixing a nonnegative fraction of the target into a proposal bounds the self-normalized
asymptotic variance uniformly over the residual proposal. -/
theorem snisAsymptoticVariance_defensive_le (p r : Measure α) {a : ℝ≥0}
    [SigmaFinite (a • p + (1 - a) • r)] {f : α → ℝ}
    (hf : AEMeasurable f (a • p + (1 - a) • r)) :
    snisAsymptoticVariance p (a • p + (1 - a) • r) f ≤ evariance f p / a :=
  snisAsymptoticVariance_le_div_of_smul_le (le_add_of_nonneg_right (Measure.zero_le _)) hf

private theorem evariance_div_eq_lintegral (p : Measure α) (f : α → ℝ) {a : ℝ≥0} (ha : a ≠ 0) :
    evariance f p / a = ∫⁻ x, (a : ℝ≥0∞)⁻¹ * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂p := by
  rw [evariance, div_eq_mul_inv, mul_comm, lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr ha))]

/-- For a finite target variance, the defensive bound is attained exactly when the likelihood
ratio reaches its upper bound wherever the observable differs from its target mean. -/
theorem snisAsymptoticVariance_eq_div_iff {p q : Measure α}
    [SigmaFinite q] {a : ℝ≥0} (ha : a ≠ 0) (hpq : a • p ≤ q)
    {f : α → ℝ} (hf : AEMeasurable f q) (hfinite : evariance f p ≠ ∞) :
    snisAsymptoticVariance p q f = evariance f p / a ↔
      ∀ᵐ x ∂p, f x = ∫ y, f y ∂p ∨ p.rnDeriv q x = (a : ℝ≥0∞)⁻¹ := by
  have : SigmaFinite p := by
    have : SigmaFinite (a • p) := sigmaFinite_of_le q hpq
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using
      (inferInstance : SigmaFinite (a⁻¹ • (a • p)))
  have hac : p ≪ q := (absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr ha)).trans
    (Measure.absolutelyContinuous_of_le hpq)
  let c := (a : ℝ≥0∞)⁻¹
  let g := fun x ↦ ‖f x - ∫ y, f y ∂p‖ₑ ^ 2
  have hw : ∀ᵐ x ∂p, p.rnDeriv q x ≤ c := hac.ae_le (rnDeriv_le_inv_of_nnreal_smul_le hpq)
  have hg : AEMeasurable g p := ((hf.mono_ac hac).sub_const _).eNorm.pow_const 2
  have hcmp : (fun x ↦ p.rnDeriv q x * g x) ≤ᵐ[p] (fun x ↦ c * g x) :=
    hw.mono fun _ h ↦ mul_le_mul_left h _
  have hct : c ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr ha)
  have htop : (∫⁻ x, p.rnDeriv q x * g x ∂p) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae hcmp)
    rw [lintegral_const_mul' _ _ hct]
    exact ENNReal.mul_ne_top hct hfinite
  rw [snisAsymptoticVariance_eq_lintegral_rnDeriv hac hf, evariance_div_eq_lintegral p f ha]
  refine (lintegral_eq_iff_ae_eq_of_ae_le htop
    (show AEMeasurable (fun x ↦ c * g x) p from aemeasurable_const.mul hg) hcmp).trans ?_
  constructor
  · intro he
    filter_upwards [he] with x hx
    by_cases hz : f x = ∫ y, f y ∂p
    · exact Or.inl hz
    · have hgz : g x ≠ 0 := by simp [g, sub_ne_zero.mpr hz]
      exact Or.inr ((ENNReal.mul_left_inj hgz (by dsimp [g]; finiteness)).mp hx)
  · intro he
    filter_upwards [he] with x hx
    rcases hx with hz | hw'
    · simp [g, hz]
    · simp [c, hw']

/-- A singular residual contributes no weight on the target, so the defensive
self-normalized variance bound is attained for every proposal-measurable integrand. -/
theorem snisAsymptoticVariance_defensive_eq_of_mutuallySingular
    (p r : Measure α) [SigmaFinite p] [SigmaFinite r] {a : ℝ≥0} (ha : a ≠ 0)
    (hs : p ⟂ₘ r) {f : α → ℝ} (hf : AEMeasurable f (a • p + (1 - a) • r)) :
    snisAsymptoticVariance p (a • p + (1 - a) • r) f = evariance f p / a := by
  have hac : p ≪ a • p := absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr ha)
  have hsing : (a • p) ⟂ₘ ((1 - a) • r) :=
    hs.mono_ac smul_absolutelyContinuous smul_absolutelyContinuous
  have hadd := hac.ae_le (rnDeriv_add_right_of_absolutelyContinuous_of_mutuallySingular hac hsing)
  have hw : ∀ᵐ x ∂p, p.rnDeriv (a • p + (1 - a) • r) x = (a : ℝ≥0∞)⁻¹ := by
    filter_upwards [hadd, rnDeriv_smul_right' p p ha, rnDeriv_self p] with x hx h1 h2
    simp [hx, h1, Pi.smul_apply, h2, ENNReal.coe_inv ha]
  rw [snisAsymptoticVariance_eq_lintegral_rnDeriv (hac.add_right _) hf,
    evariance_div_eq_lintegral p f ha]
  apply lintegral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]

end TauCeti.Probability
