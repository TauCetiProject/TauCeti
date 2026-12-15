/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The tilted law of a weight sequence as an offspring law

For weights `w : ℕ → ℝ≥0∞` and `t ∈ [0, ∞]`, let `Φ(t) = ∑ w_k t^k`. The *tilted law*
`TauCeti.Probability.tiltedLaw w t` is the measure on `ℕ` with mass `w_k t^k / Φ(t)` at `k`. When
`0 < Φ(t) < ∞` it is a probability measure and an offspring law for Bienaymé–Galton–Watson (BGW)
trees. If additionally `0 < t < ∞`, then for sizes with positive conditioning probability its
size-conditioned BGW trees are the simply generated trees of `w` (Janson, Lemmas 4.1 and 4.2);
that identification needs simply generated laws and is not part of this file.

The law, its masses and its comparison with Mathlib's exponential tilt are in
`TauCeti.MeasureTheory.Measure.Tilted`. This file computes its offspring mean.

## Main results

* `TauCeti.Probability.offspringMean_tiltedLaw`: its mean is the series
  `Ψ(t) = ∑ k w_k t^k / Φ(t)` in `[0, ∞]` (Janson, (3.6) and (4.9)). It may be `∞` when `Φ(t)` is
  finite, for instance for `w_k = (k + 1)⁻²` at `t = 1`, where no derivative of `Φ` exists.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probability Surveys 9 (2012), (3.6), Lemmas 4.1 and 4.2, pp. 7–11.
* Ported in part from random-trees-lean v1.0.1 (I. Kortchemski), modules
  `BGW.Probability.WeightedFinite` (laws of normalized weights) and
  `BGW.Probability.BridgeConvergence.TiltedA2` (exponentially tilted step laws).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- The mean of the tilted law is the series `Ψ(t) = ∑ k w_k t^k / Φ(t)` in `[0, ∞]`. It needs no
hypothesis, and may be `∞` while `Φ(t)` is finite. -/
theorem offspringMean_tiltedLaw (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    (tiltedLaw w t).offspringMean = (∑' k, k * w k * t ^ k) / ∑' k, w k * t ^ k := by
  rw [Measure.offspringMean_eq_tsum]
  simp only [tiltedLaw_singleton, div_eq_mul_inv, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]

end TauCeti.Probability
