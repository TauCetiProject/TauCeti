/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.GameTheory.Potential
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Defs

/-!
# Congestion games and Rosenthal's theorem

In an atomic congestion game each player chooses a strategy, which uses a finite set of
resources, and every user of a resource pays the cost of that resource at its load, the number of
players using it. A player's cost is the sum of the costs of the resources it uses. Rosenthal's
potential, the sum over the resources of the costs at the loads `1, …, load`, follows every
unilateral deviation exactly, with no hypothesis on the resource costs. So every congestion game
with finitely many resources is an exact potential game, and one that also has finitely many
profiles, at least one profile and costs in a linearly ordered additive group has a pure Nash
equilibrium.

## Main definitions

* `TauCeti.CongestionGame N E A R`: a congestion game with players `N`, resources `E`, strategies
  `A i` and resource costs in `R`.
* `TauCeti.CongestionGame.load G a e`: the number of players whose strategy at `a` uses `e`.
* `TauCeti.CongestionGame.playerCost G i a`: the cost of player `i` at `a`.
* `TauCeti.CongestionGame.rosenthalPotential G a`: Rosenthal's potential
  `Σ_e Σ_{k = 1}^{load a e} resourceCost e k`.

## Main statements

* `TauCeti.CongestionGame.isExactPotential_rosenthalPotential`: Rosenthal's potential is an exact
  potential of the cost game `G.playerCost` when there are finitely many resources, for
  arbitrary resource costs and arbitrary strategy sets.
* `TauCeti.CongestionGame.exists_isPureNashEquilibrium`: a congestion game with finitely many
  resources, finitely many profiles, at least one profile and costs in a linearly ordered
  additive group has a pure Nash equilibrium.
* `TauCeti.CongestionGame.sum_playerCost`: the sum of the players' costs is
  `Σ_e load a e • resourceCost e (load a e)`.
* `TauCeti.CongestionGame.load_update_le`: a unilateral deviation raises each load by at most one.

## Implementation notes

Resource costs are functions `ℕ → R` of the load. Only their values at the loads `1, …, |N|`
enter `playerCost` and `rosenthalPotential`: a resource with load `0` contributes to neither.

## References

* R. W. Rosenthal, *A class of games possessing pure-strategy Nash equilibria*, International
  Journal of Game Theory 2 (1973). The paper was not consulted.
* T. Roughgarden, *Intrinsic robustness of the price of anarchy*, Journal of the ACM 62 (2015),
  Example 4.11.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes, Stanford University, 2013,
  Lecture 13, Theorem 1.1 and Section 2.
-/

public section

namespace TauCeti

open Finset Function

/-- A congestion game: the strategy `b : A i` of player `i` uses the finite set of resources
`uses i b`, and each user of a resource `e` used by `k` players pays `resourceCost e k`. -/
structure CongestionGame (N E : Type*) (A : N → Type*) (R : Type*) where
  /-- The resources used by each strategy of each player. -/
  uses : ∀ i, A i → Finset E
  /-- The cost of a resource to each of its users, as a function of the number of users. -/
  resourceCost : E → ℕ → R

namespace CongestionGame

variable {N E R : Type*} {A : N → Type*} [Fintype N] [DecidableEq E]
  (G : CongestionGame N E A R)

section Definitions

/-- The load of the resource `e` at the profile `a`: the number of players whose strategy at `a`
uses `e`. -/
def load (a : ∀ i, A i) (e : E) : ℕ :=
  #{i | e ∈ G.uses i (a i)}

/-- The cost of player `i` at the profile `a`: the sum, over the resources its strategy uses, of
their costs at their loads. -/
def playerCost [AddCommMonoid R] (i : N) (a : ∀ i, A i) : R :=
  ∑ e ∈ G.uses i (a i), G.resourceCost e (G.load a e)

/-- Rosenthal's potential of the profile `a`: the sum over the resources `e` of the costs of `e`
at the loads `1, …, load a e`. -/
def rosenthalPotential [Fintype E] [AddCommMonoid R] (a : ∀ i, A i) : R :=
  ∑ e, ∑ k ∈ Icc 1 (G.load a e), G.resourceCost e k

/-- Unfolding lemma for `load`. -/
theorem load_def (a : ∀ i, A i) (e : E) : G.load a e = #{i | e ∈ G.uses i (a i)} :=
  (rfl)

/-- Unfolding lemma for `playerCost`. -/
theorem playerCost_def [AddCommMonoid R] (i : N) (a : ∀ i, A i) :
    G.playerCost i a = ∑ e ∈ G.uses i (a i), G.resourceCost e (G.load a e) :=
  (rfl)

/-- Unfolding lemma for `rosenthalPotential`. -/
theorem rosenthalPotential_def [Fintype E] [AddCommMonoid R] (a : ∀ i, A i) :
    G.rosenthalPotential a = ∑ e, ∑ k ∈ Icc 1 (G.load a e), G.resourceCost e k :=
  (rfl)

end Definitions

section Load

/-- A load is at most the number of players. -/
theorem load_le_card (a : ∀ i, A i) (e : E) : G.load a e ≤ Fintype.card N := by
  rw [load_def, ← card_univ]
  exact card_filter_le _ _

variable [DecidableEq N]

/-- The load of `e` is the number of players other than `i` using `e`, plus one if player `i`
uses `e`. -/
private theorem load_eq_add (a : ∀ i, A i) (i : N) (e : E) :
    G.load a e = #{j ∈ univ.erase i | e ∈ G.uses j (a j)} +
      if e ∈ G.uses i (a i) then 1 else 0 := by
  rw [load_def, card_filter, card_filter, ← add_sum_erase _ _ (mem_univ i), add_comm]

/-- A deviation of player `i` does not change the number of other players using a resource. -/
private theorem card_filter_erase_update (a : ∀ i, A i) (i : N) (b : A i) (e : E) :
    #{j ∈ univ.erase i | e ∈ G.uses j (update a i b j)} =
      #{j ∈ univ.erase i | e ∈ G.uses j (a j)} := by
  congr 1
  exact filter_congr fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]

/-- A unilateral deviation raises the load of each resource by at most one. -/
theorem load_update_le (a : ∀ i, A i) (i : N) (b : A i) (e : E) :
    G.load (update a i b) e ≤ G.load a e + 1 := by
  rw [load_eq_add G _ i, card_filter_erase_update, update_self, load_eq_add G a i]
  split_ifs <;> omega

end Load

section Potential

variable [DecidableEq N] [Fintype E]

/-- Rosenthal's potential is the cost of player `i` plus a term that depends only on the
strategies of the other players. -/
private theorem rosenthalPotential_eq_add_playerCost [AddCommMonoid R] (a : ∀ i, A i) (i : N) :
    G.rosenthalPotential a =
      (∑ e, ∑ k ∈ Icc 1 #{j ∈ univ.erase i | e ∈ G.uses j (a j)}, G.resourceCost e k) +
        G.playerCost i a := by
  have he (e : E) : ∑ k ∈ Icc 1 (G.load a e), G.resourceCost e k =
      ∑ k ∈ Icc 1 #{j ∈ univ.erase i | e ∈ G.uses j (a j)}, G.resourceCost e k +
        if e ∈ G.uses i (a i) then G.resourceCost e (G.load a e) else 0 := by
    rw [load_eq_add G a i e]
    split_ifs
    · exact sum_Icc_succ_top (by omega) _
    · simp
  rw [rosenthalPotential_def, sum_congr rfl fun e _ ↦ he e, sum_add_distrib, Fintype.sum_ite_mem,
    playerCost_def]

/-- **Rosenthal's theorem**: Rosenthal's potential is an exact potential of a congestion game,
for arbitrary resource costs. -/
theorem isExactPotential_rosenthalPotential [AddCommGroup R] :
    IsExactPotential G.playerCost G.rosenthalPotential := by
  refine isExactPotential_iff.2 fun a i b ↦ ?_
  rw [G.rosenthalPotential_eq_add_playerCost _ i, G.rosenthalPotential_eq_add_playerCost a i]
  simp only [card_filter_erase_update, add_sub_add_left_eq_sub]

end Potential

/-- **Rosenthal's theorem**: a congestion game with finitely many resources, finitely many
profiles, at least one profile and costs in a linearly ordered additive group has a pure Nash
equilibrium. -/
theorem exists_isPureNashEquilibrium [DecidableEq N] [Finite E] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] [Finite (∀ i, A i)] [Nonempty (∀ i, A i)] :
    ∃ a, IsPureNashEquilibrium (fun _ ↦ Set.univ)
      (fun i x ↦ OrderDual.toDual (G.playerCost i x)) a :=
  have := Fintype.ofFinite E
  exists_isPureNashEquilibrium_of_isGeneralizedOrdinalPotential
    G.isExactPotential_rosenthalPotential.isOrdinalPotential.isGeneralizedOrdinalPotential

/-- The sum of the players' costs is the sum over the resources of the load times the cost at
that load. -/
theorem sum_playerCost [AddCommMonoid R] [Fintype E] (a : ∀ i, A i) :
    ∑ i, G.playerCost i a = ∑ e, G.load a e • G.resourceCost e (G.load a e) := by
  simp only [playerCost_def]
  rw [sum_comm' (t' := univ) (s' := fun e ↦ {i | e ∈ G.uses i (a i)}) (by simp)]
  simp only [sum_const, load_def]

end CongestionGame

end TauCeti
