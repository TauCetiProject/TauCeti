/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.PairSum
public import TauCeti.Probability.RandomMeasure.FactorialMoment
import TauCeti.MeasureTheory.Measure.PointMeasure.Factorial

/-!
# Mean pair sums of a point process

For nonnegative `f` jointly a.e. measurable for the second factorial moment measure,
the mean of the pair sum `∑^{≠}_{x, y ∈ N} f(x, y)` of a point process `N` is the integral of `f`
against the second factorial moment measure of `N`. When `N` has a second product density `ρ₂` with
respect to `μ`, it is `∫ f(x, y) ρ₂(x, y) μ²(d(x, y))`, the second-order Campbell formula.

## Main results

* `TauCeti.lintegral_pairSum`: the mean pair sum is an integral against the second factorial
  moment measure.
* `TauCeti.lintegral_pairSum_of_isProductDensity`: the second-order Campbell formula.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Proposition 4.1 and (4.3).
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, (4.94), p. 140.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Type*} [TopologicalSpace S]
  [R1Space S] [SigmaCompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [StandardBorelSpace S] {N : Ω → PointMeasure S} {f : S → S → ℝ≥0∞}

/-- The mean pair sum of a point process is the integral against its second factorial moment
measure for nonnegative `f` jointly a.e. measurable with respect to that measure. -/
theorem lintegral_pairSum (hN : AEMeasurable N P)
    (hf : AEMeasurable (fun z : Fin 2 → S ↦ f (z 0) (z 1))
      (P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2)) :
    ∫⁻ ω, pairSum (N ω : Measure S) f ∂P =
      ∫⁻ z, f (z 0) (z 1) ∂P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 := by
  simp_rw [PointMeasure.pairSum_eq_lintegral_factorialMeasure]
  exact (Measure.lintegral_factorialMomentMeasure
    ((PointMeasure.measurable_factorialMeasure 2).comp_aemeasurable hN) hf).symm

/-- **Second-order Campbell formula**: if the point process `N` has a second product density `ρ₂`
with respect to `μ`, then `𝔼 ∑^{≠}_{x, y ∈ N} f(x, y) = ∫ f(z₀, z₁) ρ₂(z) μ²(dz)` for every
`f ≥ 0` jointly a.e. measurable for the second factorial moment measure. -/
theorem lintegral_pairSum_of_isProductDensity (hN : AEMeasurable N P) {μ : Measure S}
    {ρ₂ : (Fin 2 → S) → ℝ≥0∞} (h : P.IsProductDensity (fun ω ↦ (N ω : Measure S)) μ 2 ρ₂)
    (hf : AEMeasurable (fun z : Fin 2 → S ↦ f (z 0) (z 1))
      (P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2)) :
    ∫⁻ ω, pairSum (N ω : Measure S) f ∂P =
      ∫⁻ z, f (z 0) (z 1) * ρ₂ z ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  simp_rw [PointMeasure.pairSum_eq_lintegral_factorialMeasure]
  exact h.lintegral_factorialMeasure
    ((PointMeasure.measurable_factorialMeasure 2).comp_aemeasurable hN) hf

end TauCeti
