/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RandomWalk
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# The order of the factors in a random walk on a noncommutative group

The random walk with step law `μ` on a group multiplies its position on the right by each new step:
started at `1`, it is `1, g₀, g₀ g₁, g₀ g₁ g₂, …` for independent steps `gᵢ` of law `μ`.
Multiplying on the left instead gives `1, g₀, g₁ g₀, g₂ g₁ g₀, …`. At each single time the two
sequences have the same law, a convolution power of `μ`
(`MeasureTheory.Measure.infinitePi_map_prod_reverse_ofFn`), so only their joint laws at several
times can tell them apart.

This file compares the joint point probabilities at times `1` and `2`. For the walk started at `1`
the probability of `x` and then `y` is `μ {x} * μ {x⁻¹ * y}`
(`MeasureTheory.Measure.markovChainLaw_multiplicativeWalk_setOf_one_two_eq`); for products in the
opposite order it is `μ {x} * μ {y * x⁻¹}`
(`MeasureTheory.Measure.infinitePi_setOf_prod_reverse_one_two_eq`). Suppose now that the steps are
`a` or `b` with probability `1/2` each, where `a` and `b` do not commute, for instance two free
generators. The walk is at `a` and then at `a * b` with probability `1/4`, and at `a` and then at
`b * a` with probability `0`. For products in the opposite order these two probabilities are
exchanged. The values `1/4` need only `a ≠ b`; the values `0` need that `a` and `b` do not commute.

## Main results

* `TauCeti.Examples.RandomWalk.markovChainLaw_setOf_eq_mul_of_ne`,
  `TauCeti.Examples.RandomWalk.markovChainLaw_setOf_eq_mul_swap_of_not_commute`: the values `1/4`
  and `0` for the walk.
* `TauCeti.Examples.RandomWalk.infinitePi_setOf_eq_mul_of_not_commute`,
  `TauCeti.Examples.RandomWalk.infinitePi_setOf_eq_mul_swap_of_ne`: the values `0` and `1/4`
  for products in the opposite order.
* `TauCeti.Examples.RandomWalk.markovChainLaw_freeGroup_setOf_eq_mul`: the walk on a free group.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, for random walks on groups by right multiplication.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open unitInterval (half)

namespace TauCeti.Examples.RandomWalk

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {a b : G}

/-- **The walk multiplies on the right.** Let `a ≠ b`. The walk whose steps are `a` or `b` with
probability `1/2` each, started at `1`, is at `a` at time `1` and at `a * b` at time `2` with
probability `1/4`. -/
theorem markovChainLaw_setOf_eq_mul_of_ne [MeasurableMul₂ G] (hab : a ≠ b) :
    markovChainLaw (dirac 1) (multiplicativeWalk (bernoulliMeasure a b half))
      {ω | ω 1 = a ∧ ω 2 = a * b} = 4⁻¹ := by
  rw [markovChainLaw_multiplicativeWalk_setOf_one_two_eq, inv_one, one_mul,
    inv_mul_cancel_left, bernoulliMeasure_half_singleton_mul_singleton hab]

/-- Let `a` and `b` not commute. The walk whose steps are `a` or `b` with probability `1/2` each,
started at `1`, has probability `0` of being at `a` at time `1` and at `b * a` at time `2`: the
second step would be `a⁻¹ * b * a`, which is neither `a` nor `b`. -/
theorem markovChainLaw_setOf_eq_mul_swap_of_not_commute [MeasurableMul₂ G]
    (hab : ¬ Commute a b) :
    markovChainLaw (dirac 1) (multiplicativeWalk (bernoulliMeasure a b half))
      {ω | ω 1 = a ∧ ω 2 = b * a} = 0 := by
  have h0 : bernoulliMeasure a b half {a⁻¹ * (b * a)} = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton _)
      (fun h ↦ hab (by simp_all [eq_inv_mul_iff_mul_eq, Commute, SemiconjBy]))
      (fun h ↦ hab (by simp_all [eq_inv_mul_iff_mul_eq, Commute, SemiconjBy]))
  rw [markovChainLaw_multiplicativeWalk_setOf_one_two_eq, h0, mul_zero]

/-- Let `a` and `b` not commute, and let `g₀, g₁, …` be independent, each `a` or `b` with
probability `1/2`. The products `g₀` and `g₁ * g₀` have probability `0` of being `a` and `a * b`:
`g₁` would be `a * b * a⁻¹`, which is neither `a` nor `b`. -/
theorem infinitePi_setOf_eq_mul_of_not_commute (hab : ¬ Commute a b) :
    infinitePi (fun _ : ℕ ↦ bernoulliMeasure a b half)
      {u | (List.ofFn fun i : Fin 1 ↦ u i).reverse.prod = a ∧
        (List.ofFn fun i : Fin 2 ↦ u i).reverse.prod = a * b} = 0 := by
  have h0 : bernoulliMeasure a b half {a * b * a⁻¹} = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton _)
      (fun h ↦ hab (by simp_all [eq_mul_inv_iff_mul_eq, Commute, SemiconjBy]))
      (fun h ↦ hab (by simp_all [eq_mul_inv_iff_mul_eq, Commute, SemiconjBy]))
  rw [infinitePi_setOf_prod_reverse_one_two_eq, h0, mul_zero]

/-- **Products in the opposite order multiply on the left.** Let `a ≠ b`, and let
`g₀, g₁, …` be independent, each `a` or `b` with probability `1/2`. The products `g₀` and `g₁ * g₀`
are `a` and `b * a` with probability `1/4`. -/
theorem infinitePi_setOf_eq_mul_swap_of_ne (hab : a ≠ b) :
    infinitePi (fun _ : ℕ ↦ bernoulliMeasure a b half)
      {u | (List.ofFn fun i : Fin 1 ↦ u i).reverse.prod = a ∧
        (List.ofFn fun i : Fin 2 ↦ u i).reverse.prod = b * a} = 4⁻¹ := by
  rw [infinitePi_setOf_prod_reverse_one_two_eq, mul_inv_cancel_right,
    bernoulliMeasure_half_singleton_mul_singleton hab]

/-- **The order of the product on a free group.** On the free group, let `a = of i` and `b = of j`
be distinct letters, and let the walk started at `1` have steps `a` or `b` with probability `1/2`
each. It is at `a` at time `1` and at `a * b` at time `2` with probability `1/4`, and at `a` at time
`1` and at `b * a` at time `2` with probability `0`. -/
theorem markovChainLaw_freeGroup_setOf_eq_mul {α : Type*} [MeasurableSpace (FreeGroup α)]
    [MeasurableSingletonClass (FreeGroup α)] [MeasurableMul₂ (FreeGroup α)] {i j : α}
    (hij : i ≠ j) :
    markovChainLaw (dirac 1)
        (multiplicativeWalk (bernoulliMeasure (FreeGroup.of i) (FreeGroup.of j) half))
        {ω | ω 1 = FreeGroup.of i ∧ ω 2 = FreeGroup.of i * FreeGroup.of j} = 4⁻¹ ∧
      markovChainLaw (dirac 1)
        (multiplicativeWalk (bernoulliMeasure (FreeGroup.of i) (FreeGroup.of j) half))
        {ω | ω 1 = FreeGroup.of i ∧ ω 2 = FreeGroup.of j * FreeGroup.of i} = 0 :=
  have h : ¬ Commute (FreeGroup.of i) (FreeGroup.of j) :=
    fun h ↦ hij (FreeGroup.eq_of_commute_of_of h)
  ⟨markovChainLaw_setOf_eq_mul_of_ne (FreeGroup.of_injective.ne hij),
    markovChainLaw_setOf_eq_mul_swap_of_not_commute h⟩

end TauCeti.Examples.RandomWalk
