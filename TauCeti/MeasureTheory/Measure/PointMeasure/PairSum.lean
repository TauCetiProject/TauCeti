/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.PairSum
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import TauCeti.MeasureTheory.Measure.PointMeasure.Factorial

/-!
# Pair sums over distinct points of a point measure

The pair sum `TauCeti.pairSum`, the sum of `f(x, y)` over the ordered pairs of distinct
occurrences of a measure, specialised to point measures: it is the integral against the second
factorial power, on rectangles it is given by the counts of the two sets and of their
intersection, and on a σ-compact R₁ space it is a measurable function of the point measure.

## Main results

* `TauCeti.PointMeasure.pairSum_eq_lintegral_factorialMeasure`: the pair sum is the integral
  against the second factorial power.
* `TauCeti.PointMeasure.pairSum_indicator_mul`: the rectangle formula.
* `TauCeti.PointMeasure.measurable_pairSum`: the pair sum of a measurable `f` is a measurable
  function of the point measure.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 4.1 (sums over pairs of distinct points).
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [StandardBorelSpace S]

/-- **Pair sums and the second factorial power.** The pair sum of `f` over a σ-finite point
measure `ξ` is the integral of `f(z₀, z₁)` against the second factorial power `ξ⁽²⁾`; `f` need not
be measurable. -/
theorem pairSum_eq_lintegral_factorialMeasure (ξ : PointMeasure S) [SigmaFinite (ξ : Measure S)]
    (f : S → S → ℝ≥0∞) :
    pairSum (ξ : Measure S) f = ∫⁻ z, f (z 0) (z 1) ∂(ξ : Measure S).factorialMeasure 2 :=
  ξ.isIntegerValued.pairSum_eq_lintegral_factorialMeasure f

/-- **Pair sums of a point measure over rectangles**: for measurable `A`, `B` with `ξ(A ∩ B)`
finite, the number of ordered pairs of distinct occurrences of `ξ` in `A × B` is
`ξ(A) ξ(B) - ξ(A ∩ B)`. -/
theorem pairSum_indicator_mul (ξ : PointMeasure S) {A B : Set S} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : (ξ : Measure S) (A ∩ B) < ∞) :
    pairSum (ξ : Measure S) (fun x y ↦ A.indicator 1 x * B.indicator 1 y) =
      (ξ : Measure S) A * (ξ : Measure S) B - (ξ : Measure S) (A ∩ B) :=
  ξ.isIntegerValued.pairSum_indicator_mul hA hB hAB

/-- On a σ-compact standard Borel R₁ space whose open sets are measurable, the pair sum of a
jointly measurable function is a measurable function of the point measure. -/
theorem measurable_pairSum [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    {f : S → S → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun ξ : PointMeasure S ↦ pairSum (ξ : Measure S) f := by
  simp_rw [pairSum_eq_lintegral_factorialMeasure]
  exact (Measure.measurable_lintegral (hf.comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))).comp (measurable_factorialMeasure 2)

end TauCeti.PointMeasure
