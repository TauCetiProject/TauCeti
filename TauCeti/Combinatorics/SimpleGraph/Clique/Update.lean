/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Logic.Function.DependsOn
public import TauCeti.Data.Finset.Update

/-!
# Updating configurations on independent sets

An update on an independent set leaves the neighbours of each of its vertices unchanged.
The locality argument comes from `TauCeti.Potential.gibbsDistributionWith_le_abs_sum_le`
in `TauCeti.Probability.Gibbs.Potential.WeakLaw`.
-/

public section

open Set Function

variable {I E β : Type*} [DecidableEq I] {G : SimpleGraph I} {Λ : Finset I} {i : I}
  {h : (I → E) → β}

/-- Updating an independent set leaves every neighbour of a member unchanged. -/
theorem SimpleGraph.IsIndepSet.eqOn_updateFinset_neighborSet (hΛ : G.IsIndepSet (Λ : Set I))
    (hi : i ∈ Λ) (ω : I → E) (ζ : Λ → E) :
    EqOn (updateFinset ω Λ ζ) ω (G.neighborSet i) :=
  fun _ hj ↦ updateFinset_apply_of_notMem fun hjΛ ↦ hΛ hi hjΛ (G.ne_of_adj hj) hj

/-- After fixing the value at `i`, a function local to its closed neighbourhood ignores
all updates on an independent set containing `i`. -/
theorem DependsOn.apply_update_updateFinset_of_isIndepSet
    (hh : DependsOn h (insert i (G.neighborSet i))) (hΛ : G.IsIndepSet (Λ : Set I))
    (hi : i ∈ Λ) (ω : I → E) (ζ : Λ → E) (y : E) :
    h (Function.update (Function.updateFinset ω Λ ζ) i y) = h (Function.update ω i y) := by
  refine hh fun j hj ↦ ?_
  rcases mem_insert_iff.1 hj with rfl | hj
  · rw [update_self, update_self]
  · rw [update_of_ne (G.ne_of_adj hj).symm, update_of_ne (G.ne_of_adj hj).symm]
    exact hΛ.eqOn_updateFinset_neighborSet hi ω ζ hj

/-- A function local to the closed neighbourhood of `i` sees only the update at `i`
when the updated vertices form an independent set containing `i`. -/
theorem DependsOn.apply_updateFinset_of_isIndepSet
    (hh : DependsOn h (insert i (G.neighborSet i))) (hΛ : G.IsIndepSet (Λ : Set I))
    (hi : i ∈ Λ) (ω : I → E) (ζ : Λ → E) :
    h (Function.updateFinset ω Λ ζ) = h (Function.update ω i (ζ ⟨i, hi⟩)) := by
  have heq := hh.apply_update_updateFinset_of_isIndepSet hΛ hi ω ζ (Function.updateFinset ω Λ ζ i)
  rw [update_eq_self, updateFinset_apply_of_mem hi] at heq
  exact heq
