/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Moments.Variance

/-!
# Defensive importance sampling

For probability measures, if the proposal dominates a positive multiple of the target, the
self-normalized asymptotic variance is bounded by the target variance divided by that multiple.
A defensive mixture with target fraction `a` supplies this domination because
`a • p ≤ a • p + (1 - a) • q`.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, Theorem 9.5,
  after Hesterberg (1995).
-/

public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α]

/-- The proposal integral of the squared weighted, target-centered observable. For probability
laws this is the asymptotic variance in the self-normalized importance sampling CLT. -/
noncomputable def snisAsymptoticVariance (p q : Measure α) (f : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, p.rnDeriv q x ^ 2 * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂q

/-- The variance is the proposal integral of the squared weight and squared centered observable. -/
theorem snisAsymptoticVariance_def (p q : Measure α) (f : α → ℝ) :
    snisAsymptoticVariance p q f = ∫⁻ x, p.rnDeriv q x ^ 2 * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂q := by
  rw [snisAsymptoticVariance]

/-- A proposal dominating a positive fraction `a` of the target bounds the self-normalized
asymptotic variance by the target variance divided by `a`. In particular this covers a defensive
mixture with arbitrary residual proposal. -/
theorem snisAsymptoticVariance_le_div_of_smul_le {p q : Measure α}
    [SigmaFinite q] {a : ℝ≥0} (ha : a ≠ 0) (hpq : a • p ≤ q) {f : α → ℝ}
    (hf : AEMeasurable f q) : snisAsymptoticVariance p q f ≤ evariance f p / a := by
  have : SigmaFinite (a • p) := sigmaFinite_of_le q hpq
  have : SigmaFinite p := by
    have hs : SigmaFinite (a⁻¹ • (a • p)) := inferInstance
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hs
  let g := fun x ↦ ‖f x - ∫ y, f y ∂p‖ₑ ^ 2
  have hg : AEMeasurable g q := (hf.sub_const _).eNorm.pow_const _
  have hac : p ≪ q :=
    (absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 ha)).trans hpq.absolutelyContinuous
  have hw : ∀ᵐ x ∂q, p.rnDeriv q x ≤ (a : ℝ≥0∞)⁻¹ := by
    filter_upwards [rnDeriv_smul_left' p q a, rnDeriv_le_one_of_le hpq] with x hx hle
    change (a • p).rnDeriv q x ≤ 1 at hle
    rw [hx] at hle
    change (a : ℝ≥0∞) * p.rnDeriv q x ≤ 1 at hle
    calc p.rnDeriv q x = (a : ℝ≥0∞)⁻¹ * (a * p.rnDeriv q x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 ha) ENNReal.coe_ne_top,
            one_mul]
      _ ≤ (a : ℝ≥0∞)⁻¹ * 1 := by gcongr
      _ = _ := mul_one _
  calc snisAsymptoticVariance p q f ≤ ∫⁻ x, (a : ℝ≥0∞)⁻¹ * (p.rnDeriv q x * g x) ∂q := by
         apply lintegral_mono_ae
         filter_upwards [hw] with x hx
         change p.rnDeriv q x ^ 2 * g x ≤ _
         rw [sq, ← mul_assoc]
         gcongr
       _ = (a : ℝ≥0∞)⁻¹ * ∫⁻ x, g x ∂p := by
         rw [lintegral_const_mul'' _ (f := fun x ↦ p.rnDeriv q x * g x)
           ((measurable_rnDeriv p q).aemeasurable.mul hg),
           lintegral_rnDeriv_mul hac hg]
       _ = evariance f p / a := by rw [div_eq_mul_inv, mul_comm]; rfl

end ProbabilityTheory
