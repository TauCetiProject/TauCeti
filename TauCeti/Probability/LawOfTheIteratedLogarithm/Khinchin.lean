/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.LawOfTheIteratedLogarithm.ClusterSet
import TauCeti.Probability.LawOfTheIteratedLogarithm.LowerHalf

/-!
# Khinchin's law of the iterated logarithm

Let `X 0, X 1, …` be independent random signs, each taking the values `1` and `-1` with probability
`1 / 2`, and let `S n = ∑ k < n, X k`. Khinchin's law says that almost surely the upper and lower
limits of `S n / √(2 n log log n)` are `1` and `-1`. It is the case `σ = 1` of the Hartman–Wintner
law, since a random sign has mean `0` and `X k ^ 2 = 1`. The cluster set of the normalised sums is
then the whole interval `[-1, 1]`.

## Main results

* `TauCeti.Probability.khinchin_lil`: Khinchin's law of the iterated logarithm;
* `TauCeti.Probability.khinchin_lil_clusterPt`: almost surely the cluster points of
  `S n / √(2 n log log n)` are exactly the points of `[-1, 1]`.

## References

* A. Khintchine, *Über einen Satz der Wahrscheinlichkeitsrechnung*, Fundamenta Mathematicae 6
  (1924), 9–20.
* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Khinchin's law of the iterated logarithm** (Khinchin, 1924). If the `X k` are independent and
each has the Rademacher law, then almost surely the upper limit of
`(∑ k < n, X k) / √(2 * n * log (log n))` is `1` and its lower limit is `-1`, both taken in
`EReal`. -/
theorem khinchin_lil (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P,
      limsup (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal))
          atTop = 1 ∧
        liminf (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal))
          atTop = -1 := by
  simpa [(hlaw 0).integral_pow_rademacherMeasure] using
    hartman_wintner (fun k ↦ (hlaw k).identDistrib (hlaw 0)) ((hlaw 0).memLp_rademacherMeasure 2)
      (hlaw 0).integral_rademacherMeasure hindep

/-- **The cluster set in Khinchin's law of the iterated logarithm.** If the `X k` are independent
and each has the Rademacher law, then almost surely a real number `c` is a cluster point of
`(∑ k < n, X k) / √(2 * n * log (log n))` if and only if `-1 ≤ c ≤ 1`. -/
theorem khinchin_lil_clusterPt (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P)
    (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      MapClusterPt c atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) ↔
        c ∈ Set.Icc (-1) 1 := by
  simpa [(hlaw 0).integral_pow_rademacherMeasure] using
    hartman_wintner_clusterPt (fun k ↦ (hlaw k).identDistrib (hlaw 0))
      ((hlaw 0).memLp_rademacherMeasure 2) (hlaw 0).integral_rademacherMeasure hindep

end TauCeti.Probability
