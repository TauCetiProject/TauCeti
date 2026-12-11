/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Moments.Variance

/-!
# Self-normalized importance-sampling variance

The self-normalized importance-sampling variance is the proposal integral of the square of the
weighted, target-centered observable. Under absolute continuity of the target with respect to the
proposal it is also a target integral with a single weight. If the weight is bounded by `c` almost
everywhere under the proposal, the variance is at most `c` times the extended target variance,
even when the target has a singular part.
The bounded-weight estimate applies when the proposal dominates a positive fraction of the target.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α]

/-- The proposal integral of the squared weighted, target-centered observable. For probability
laws with `p ≪ q` and square-integrable influence, this is the asymptotic variance in the
self-normalized importance sampling central limit theorem. -/
noncomputable def snisAsymptoticVariance (p q : Measure α) (f : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (p.rnDeriv q x * ‖f x - ∫ y, f y ∂p‖ₑ) ^ 2 ∂q

/-- Expand the square of the weighted influence into the squared density times its squared norm. -/
theorem snisAsymptoticVariance_def (p q : Measure α) (f : α → ℝ) :
    snisAsymptoticVariance p q f = ∫⁻ x, p.rnDeriv q x ^ 2 * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂q := by
  simp only [snisAsymptoticVariance, mul_pow]

/-- Under absolute continuity the same variance is the target integral with a single weight. -/
theorem snisAsymptoticVariance_eq_lintegral_rnDeriv {p q : Measure α}
    [p.HaveLebesgueDecomposition q] (hac : p ≪ q) {f : α → ℝ} (hf : AEMeasurable f q) :
    snisAsymptoticVariance p q f = ∫⁻ x, p.rnDeriv q x * ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 ∂p := by
  simp only [snisAsymptoticVariance_def, sq (p.rnDeriv q _), mul_assoc]
  exact lintegral_rnDeriv_mul hac ((measurable_rnDeriv p q).aemeasurable.mul
    ((hf.sub_const _).eNorm.pow_const 2))

/-- A proposal-a.e. weight bound controls the squared weighted variance even when the target
has a singular part. The bound requires neither absolute continuity nor σ-finiteness. -/
theorem snisAsymptoticVariance_le_mul_of_rnDeriv_le {p q : Measure α} {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂q, p.rnDeriv q x ≤ c) {f : α → ℝ} (hf : AEMeasurable f q) :
    snisAsymptoticVariance p q f ≤ c * evariance f p := by
  set g := fun x ↦ ‖f x - ∫ y, f y ∂p‖ₑ ^ 2 with hg_def
  have hg : AEMeasurable g q := (hf.sub_const _).eNorm.pow_const _
  rw [snisAsymptoticVariance_def, evariance, ← hg_def]
  calc
    _ ≤ ∫⁻ x, c * (p.rnDeriv q x * g x) ∂q := by
      apply lintegral_mono_ae
      filter_upwards [hc] with x hx
      rw [sq, ← mul_assoc]
      gcongr
    _ = c * ∫⁻ x, g x ∂q.withDensity (p.rnDeriv q) := by
      rw [lintegral_const_mul'' _ (f := fun x ↦ p.rnDeriv q x * g x)
          ((measurable_rnDeriv p q).aemeasurable.mul hg),
        lintegral_withDensity_eq_lintegral_mul₀ (measurable_rnDeriv p q).aemeasurable hg]
      simp only [Pi.mul_apply]
    _ ≤ _ := by
      gcongr
      exact withDensity_rnDeriv_le p q

end TauCeti.Probability
