/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.Probability.MarkovChain.Coupling.Mixing

/-!
# The distance between starts is at most the probability of not coalescing

Let `f` be a random mapping representation of a kernel `κ`, driven by independent noise with a
common law. The backward composition `F_t` and the forward composition `G_t` of `t` random maps
send each state `x` to a random state of law `(κ ^ t) x`, so for any two states `x` and `y` the
pair `(F_t x, F_t y)` is a coupling of the rows `(κ ^ t) x` and `(κ ^ t) y`, and so is
`(G_t x, G_t y)`. The coupling inequality then bounds half their total variation distance by the
probability that the two coordinates differ, hence by the probability that the composition is not
constant. Taking the supremum over pairs of states,

```text
κ.tvBetweenStarts t ≤ P(F_t is not constant),    κ.tvBetweenStarts t ≤ P(G_t is not constant),
```

where `κ.tvBetweenStarts t` is the worst-case distance between the `t`-step laws of `κ`. The
backward coalescence time `T` of coupling from the past, the least `t` at which `F_t` is constant,
exceeds `t` exactly when `F_t` is not constant, so the first bound is the lower bound
`κ.tvBetweenStarts t ≤ P(T > t)` on the tail of `T`; the second is the classical bound by the
grand coupling of the forward chains.

The state space need not be finite or countable, nor have measurable singletons, and the event
that a composition is not constant need not be measurable.

## Main statements

* `TauCeti.Probability.tvBetweenStarts_le_measureReal_exists_backwardMap_ne`: the distance between
  starts is at most the probability that the backward composition is not constant.
* `TauCeti.Probability.tvBetweenStarts_le_measureReal_exists_forwardMap_ne`: the distance between
  starts is at most the probability that the forward composition is not constant.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Theorem 5.4 and §5.4 (the grand coupling),
  and Chapter 25, by J. G. Propp and D. B. Wilson (coupling from the past).
* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252.
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace TauCeti.Probability

variable {S ξ Ω : Type*} [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω]
  {f : S → ξ → S} {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ} {κ : Kernel S S}

/-- **The distance between starts is at most the probability of not coalescing.** For a jointly
measurable random mapping representation `f` of `κ` driven by independent noise with a common law,
the worst-case distance between the `t`-step laws of `κ` is at most the probability that the
backward composition `F_t` of `t` random maps is not constant. -/
theorem tvBetweenStarts_le_measureReal_exists_backwardMap_ne (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (t : ℕ) :
    κ.tvBetweenStarts t ≤ P.real {ω | ∃ x y,
      backwardMap f (fun i => U i ω) t x ≠ backwardMap f (fun i => U i ω) t y} := by
  have := hindep.isProbabilityMeasure
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  exact κ.tvBetweenStarts_le_measureReal_exists_apply_ne
    (fun x => ((measurable_pi_apply x).comp (measurable_backwardMap hf t)).comp_aemeasurable hU)
    (map_backwardMap_apply hf hindep hlaw hrep t)

/-- **The grand coupling bound on the distance between starts.** For a jointly measurable random
mapping representation `f` of `κ` driven by independent noise with a common law, the worst-case
distance between the `t`-step laws of `κ` is at most the probability that the forward composition
`G_t` of `t` random maps is not constant, that is, that the chains started from some two states and
driven by the same noise have not met by time `t`. -/
theorem tvBetweenStarts_le_measureReal_exists_forwardMap_ne (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (t : ℕ) :
    κ.tvBetweenStarts t ≤ P.real {ω | ∃ x y,
      forwardMap f (fun i => U i ω) t x ≠ forwardMap f (fun i => U i ω) t y} := by
  have := hindep.isProbabilityMeasure
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  exact κ.tvBetweenStarts_le_measureReal_exists_apply_ne
    (fun x => ((measurable_pi_apply x).comp (measurable_forwardMap hf t)).comp_aemeasurable hU)
    (map_forwardMap_apply hf hindep hlaw hrep t)

end TauCeti.Probability
