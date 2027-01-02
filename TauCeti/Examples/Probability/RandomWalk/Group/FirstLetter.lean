/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Tail.Basic
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.FirstLetter
import TauCeti.Probability.Process.Tail.ShiftInvariant

/-!
# A nontrivial tail event of the simple random walk on the free group of rank two

For the simple random walk on the free group on two generators `a` and `b`, started at `1`, the
event that the reduced word of the walk begins with `a` at all large times is a tail event of
probability `1/4`. So the tail σ-algebra of this walk is not trivial. By contrast, for the simple
random walk on `ℤ` started at a fixed point, whose Avez entropy is zero, the tail σ-algebra is
trivial.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.7, p. 474 (for a walk on a countable group started at a fixed point, with a step law of
  finite entropy, the tail σ-algebra is trivial exactly when the Avez entropy vanishes).
-/

public section

open MeasureTheory Measure FreeGroup Filter TauCeti.Probability

namespace TauCeti.Examples.RandomWalk

/-- For the simple random walk on a free group on two generators started at `1`, the event that the
first letter is eventually the generator `of a` is a tail event of probability `1/4`. -/
theorem measurableSet_pathTail_and_markovChainLaw_eq_inv_four {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace (FreeGroup α)] [MeasurableSingletonClass (FreeGroup α)]
    (hα : Fintype.card α = 2) (a : α) :
    MeasurableSet[pathTail (FreeGroup α)] {ω | ∀ᶠ n in atTop, ω n ∈ startsWith (a, true)} ∧
      markovChainLaw (dirac 1) (multiplicativeWalk (freeWalkStep α))
        {ω | ∀ᶠ n in atTop, ω n ∈ startsWith (a, true)} = 4⁻¹ := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨invariants_shift_le_pathTail _
    MeasurableSet.of_discrete.measurableSet_invariants_shift_setOf_eventually_mem, ?_⟩
  rw [markovChainLaw_freeWalkStep_setOf_eventually_mem_startsWith, hα]
  norm_num

end TauCeti.Examples.RandomWalk
