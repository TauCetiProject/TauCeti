/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.SpecialFunctions.Exp.ExpNegRemainder
public import TauCeti.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!
# Integrability of the exponential remainder

For a finite measure `P` and an integrable real variable `X` bounded below by any constant `b`
almost surely, `z ↦ expNegRemainder z X` is integrable for every `0 ≤ z`. This makes expectations
of `expNegRemainder y (X / B)` well defined for bounded-below variables, as they appear in the
Laplace expansion of normalized sums.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
namespace MeasureTheory
/-- The exponential remainder composed with an integrable random variable bounded below by `b` is
integrable, provided `P` is finite and `0 ≤ y`. -/
theorem Integrable.expNegRemainder_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hXint : Integrable X P) {b : ℝ}
    (hlower : ∀ᵐ ω ∂P, b ≤ X ω) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun ω : Ω => TauCeti.expNegRemainder y (X ω)) P := by
  have hXmeas : AEMeasurable X P := hXint.aemeasurable
  have hexp : Integrable (fun ω : Ω => Real.exp ((-y) * (X ω))) P :=
    TauCeti.integrable_exp_mul_of_ge (-y) b (by linarith) hXmeas hlower
  have h := (hexp.sub (integrable_const (1 : ℝ))).add (hXint.const_mul y)
  refine h.congr ?_
  filter_upwards with ω
  simp only [Pi.add_apply, Pi.sub_apply, TauCeti.expNegRemainder_def]
end MeasureTheory
