/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.SelfNormalized
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Defensive importance sampling

A proposal dominating a positive multiple of the target bounds the self-normalized asymptotic
variance by its reciprocal times the target variance. The mixture with residual measure `r`
satisfies `a • p ≤ a • p + (1 - a) • r`.

See Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, Theorem 9.5,
after Hesterberg (1995).
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α]

/-- A proposal dominating a positive fraction of the target bounds the self-normalized
asymptotic variance by the target variance divided by that fraction. -/
theorem snisAsymptoticVariance_le_div_of_smul_le {p q : Measure α} [SigmaFinite q]
    {a : ℝ≥0} (ha : a ≠ 0) (hpq : a • p ≤ q) {f : α → ℝ} (hf : AEMeasurable f q) :
    snisAsymptoticVariance p q f ≤ evariance f p / a := by
  have hle : p ≤ a⁻¹ • q := calc
    p = a⁻¹ • (a • p) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ ≤ a⁻¹ • q := smul_le_smul_left _ hpq
  have hw := rnDeriv_le_of_le_smul (μ := p) (ν := q) (c := ((a⁻¹ : ℝ≥0) : ℝ≥0∞))
    (by simpa only [ENNReal.smul_def] using hle)
  simpa only [ENNReal.coe_inv ha, div_eq_mul_inv, mul_comm] using
    snisAsymptoticVariance_le_mul_of_rnDeriv_le hw hf

/-- Mixing a positive fraction of the target into a proposal bounds the self-normalized
asymptotic variance uniformly over the residual proposal. -/
theorem snisAsymptoticVariance_defensive_le (p r : Measure α) {a : ℝ≥0} (ha : a ≠ 0)
    [SigmaFinite (a • p + (1 - a) • r)] {f : α → ℝ}
    (hf : AEMeasurable f (a • p + (1 - a) • r)) :
    snisAsymptoticVariance p (a • p + (1 - a) • r) f ≤ evariance f p / a :=
  snisAsymptoticVariance_le_div_of_smul_le ha (fun _ ↦ le_self_add) hf

end TauCeti.Probability
