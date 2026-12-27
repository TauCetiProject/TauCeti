/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.Distributions.Bernoulli.Uniform

/-!
# Stochastic order of Bernoulli laws

The Bernoulli law `Ber(a, b, p)` takes the value `a` with probability `p` and the value `b`
otherwise. If `b ≤ a`, it increases with `p` in the usual stochastic order. Finite products of
such laws are then ordered by `TauCeti.StochasticLE.pi`. The corresponding statements for sums of
independent indicators are `TauCeti.Probability.stochasticLE_binomial` and those of
`TauCeti.Probability.Distributions.PoissonBinomial.StochasticOrder`.

## Main statements

* `TauCeti.Probability.stochasticLE_bernoulliMeasure`: `Ber(a, b, p) ≤st Ber(a, b, q)` for `b ≤ a`
  and `p ≤ q`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Section 1.A.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace TauCeti.Probability

/-- Raising the probability of the larger value increases a Bernoulli law in the usual stochastic
order. -/
theorem stochasticLE_bernoulliMeasure {α : Type*} [MeasurableSpace α] [Preorder α] {a b : α}
    (hab : b ≤ a) {p q : I} (hpq : p ≤ q) :
    StochasticLE (bernoulliMeasure a b p) (bernoulliMeasure a b q) := by
  have hm (r : I) : Measurable fun x : I ↦ if r < x then b else a :=
    .ite measurableSet_Ioi measurable_const measurable_const
  rw [← map_volume_ite_lt_eq_bernoulliMeasure, ← map_volume_ite_lt_eq_bernoulliMeasure]
  refine stochasticLE_map_of_ae_le (hm p).aemeasurable (hm q).aemeasurable (ae_of_all _ fun x ↦ ?_)
  split_ifs with h₁ h₂ h₂
  exacts [le_rfl, hab, absurd (hpq.trans_lt h₂) h₁, le_rfl]

end TauCeti.Probability
