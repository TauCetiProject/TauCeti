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
# Pair sums of point measures

On a σ-compact R₁ space with a standard Borel structure containing the open sets,
measurability of the second factorial power gives measurability of pair sums.

## Main results

* `TauCeti.PointMeasure.pairSum_indicator_mul`: the rectangle formula for a point measure.
* `TauCeti.PointMeasure.measurable_pairSum`: the pair sum of a measurable `f` is a measurable
  function of the point measure.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 4.1 (sums over pairs of distinct points).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.5)–(4.7), p. 28 (the factorial measure of order two).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.PointMeasure

/-- **Pair sums of a point measure over rectangles**: for measurable `A`, `B` with `ξ(A ∩ B)`
finite, the number of ordered pairs of distinct occurrences of `ξ` in `A × B` is
`ξ(A) ξ(B) - ξ(A ∩ B)`. -/
theorem pairSum_indicator_mul {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [StandardBorelSpace S] (ξ : PointMeasure S) [SigmaFinite (ξ : Measure S)] {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : (ξ : Measure S) (A ∩ B) < ∞) :
    pairSum (ξ : Measure S) (fun x y ↦ A.indicator 1 x * B.indicator 1 y) =
      (ξ : Measure S) A * (ξ : Measure S) B - (ξ : Measure S) (A ∩ B) :=
  ξ.isIntegerValued.pairSum_indicator_mul hA hB hAB

section Measurable

variable {S : Type*} [TopologicalSpace S] [R1Space S] [SigmaCompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [StandardBorelSpace S]

/-- The pair sum of a jointly measurable function is a measurable function of the point measure.
-/
theorem measurable_pairSum {f : S → S → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun ξ : PointMeasure S ↦ pairSum (ξ : Measure S) f := by
  have hg : Measurable fun p : Fin 2 → S ↦ f (p 0) (p 1) :=
    hf.comp (show Measurable fun p : Fin 2 → S ↦ (p 0, p 1) by fun_prop)
  simp_rw [fun ξ : PointMeasure S ↦ ξ.isIntegerValued.pairSum_eq_lintegral_factorialMeasure f]
  exact (Measure.measurable_lintegral hg).comp (measurable_factorialMeasure 2)

end Measurable

end TauCeti.PointMeasure
