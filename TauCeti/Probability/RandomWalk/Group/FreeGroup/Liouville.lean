/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Free
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Speed
import TauCeti.Probability.RandomWalk.Group.Irreducible
import TauCeti.Probability.RandomWalk.Group.KarlssonLedrappier

/-!
# The simple random walk on a free group has nonconstant bounded harmonic functions

For a finite type `α` with at least two elements, the simple random walk on `FreeGroup α`, with
step law `TauCeti.freeWalkStep α`, does not have the Liouville property: some bounded function that
is its own average over one step is not constant. The step law is symmetric and the walk has
positive speed `(k - 1)/k`, `k = |α|`, for the reduced word length, whereas by the theorem of
Karlsson and Ledrappier (`MeasureTheory.Measure.walkSpeed_eq_zero_of_hasLiouvilleProperty`) a
symmetric walk with the Liouville property has speed `0`.

Since the walk is irreducible, this means that its path space carries shift-invariant events
of probability strictly between `0` and `1`, from every starting point. Such an event is in
particular a tail event (`TauCeti.Probability.invariants_shift_le_pathTail`).

In rank one the walk is the simple random walk on `ℤ`, whose bounded harmonic functions are
constant, so the assumption on the rank cannot be dropped.

## Main results

* `TauCeti.not_hasLiouvilleProperty_multiplicativeWalk_freeWalkStep`: for `|α| ≥ 2` the simple
  random walk on `FreeGroup α` does not have the Liouville property.
* `TauCeti.exists_measurableSet_invariants_markovChainLaw_dirac_freeWalkStep_ne_zero_and_ne_one`:
  for `|α| ≥ 2` and every start, some shift-invariant event has probability neither `0` nor `1`.

## References

* A. Karlsson and F. Ledrappier, Linear drift and Poisson boundary for random walks, *Pure Appl.
  Math. Q.* 3 (2007), 1027–1036.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  (13.5), p. 429, for the speed, and Corollary 14.13 and Proposition 14.22, pp. 479–483.
-/

public section

open MeasureTheory Measure FreeGroup TauCeti.Probability

namespace TauCeti

variable {α : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace (FreeGroup α)]
  [MeasurableSingletonClass (FreeGroup α)]

/-- **The simple random walk on a free group of rank at least two is not Liouville**: it has a
bounded harmonic function that is not constant. -/
theorem not_hasLiouvilleProperty_multiplicativeWalk_freeWalkStep :
    ¬ (multiplicativeWalk (freeWalkStep α)).HasLiouvilleProperty := by
  classical
  intro hL
  have hmul (g h : FreeGroup α) : ((g * h).norm : ℝ) ≤ g.norm + h.norm := by
    exact_mod_cast norm_mul_le g h
  have hint := integrable_freeWalkStep (α := α) fun g ↦ (g.norm : ℝ)
  have hzero := walkSpeed_eq_zero_of_hasLiouvilleProperty (freeWalkStep α) (by simp) hmul
    (by simp) hint hL
  -- The speed is `(k - 1)/k`, which is positive for `k ≥ 2`.
  have hlim := tendsto_integral_div_walkSpeed .of_discrete (fun _ ↦ Nat.cast_nonneg _) hmul hint
  have hspeed := tendsto_nhds_unique hlim tendsto_integral_norm_mconvolutionPower_freeWalkStep_div
  have hk : (1 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.one_lt_card
  have : (0 : ℝ) < (Fintype.card α - 1) / Fintype.card α := div_pos (by linarith) (by linarith)
  linarith

/-- For the simple random walk on a free group of rank at least two, started at any point, some
shift-invariant event of path space has probability neither `0` nor `1`. -/
theorem exists_measurableSet_invariants_markovChainLaw_dirac_freeWalkStep_ne_zero_and_ne_one
    (x : FreeGroup α) :
    ∃ A : Set (ℕ → FreeGroup α), MeasurableSet[MeasurableSpace.invariants (shift _)] A ∧
      markovChainLaw (dirac x) (multiplicativeWalk (freeWalkStep α)) A ≠ 0 ∧
      markovChainLaw (dirac x) (multiplicativeWalk (freeWalkStep α)) A ≠ 1 := by
  classical
  have := isIrreducible_count_multiplicativeWalk_freeGroup (freeWalkStep α)
    (by simp [ENNReal.mul_eq_top])
  have h := not_hasLiouvilleProperty_multiplicativeWalk_freeWalkStep (α := α)
  rw [ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_invariants_trivial x] at h
  push Not at h
  exact h

end TauCeti
