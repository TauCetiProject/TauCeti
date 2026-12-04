/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Data.Fintype.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-!
# Orders and marginal vectors of cooperative games

An order of a finite player set `ι` is an equivalence from `ι` to `Fin (Fintype.card ι)`:
its value at a player is that player's position. The coalition `orderPrefix σ k` consists of
players in the first `k` positions, and `predecessors σ i` consists of those strictly before `i`.
The marginal vector assigns each player the change in worth when it joins its predecessors.

The sum of marginal payoffs over any prefix telescopes to the worth of that prefix minus the
worth of the empty coalition. Thus the total marginal payoff is the grand coalition's worth
exactly when the empty coalition has worth zero. No normalization or nonempty-player assumption
is imposed. Marginal vectors are linear in worth functions and recover additive payoffs.

The marginal-vector convention is that of L. S. Shapley, *Notes on n-person games VII: cores of
convex games*, RAND RM-4571-PR (1965), Section 2.3, equations (9)–(10).
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι]

/-- The players in the first `k` positions of an order. If `k` is at least the number of
players, this is the grand coalition. -/
def orderPrefix (σ : ι ≃ Fin (Fintype.card ι)) (k : ℕ) : Finset ι :=
  univ.filter fun i ↦ (σ i).val < k

/-- A player belongs to a prefix exactly when its position is less than the prefix length. -/
@[simp]
theorem mem_orderPrefix (σ : ι ≃ Fin (Fintype.card ι)) (k : ℕ) (i : ι) :
    i ∈ orderPrefix σ k ↔ (σ i).val < k := by
  simp [orderPrefix]

/-- The prefix of length zero has no players. -/
@[simp]
theorem orderPrefix_zero (σ : ι ≃ Fin (Fintype.card ι)) : orderPrefix σ 0 = ∅ := by
  ext i
  simp

/-- A prefix containing every position is the grand coalition. -/
theorem orderPrefix_eq_univ (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ}
    (hk : Fintype.card ι ≤ k) : orderPrefix σ k = univ := by
  ext i
  simp only [mem_orderPrefix, mem_univ, iff_true]
  exact lt_of_lt_of_le (σ i).isLt hk

/-- The full-length prefix is the grand coalition. -/
@[simp]
theorem orderPrefix_card_eq_univ (σ : ι ≃ Fin (Fintype.card ι)) :
    orderPrefix σ (Fintype.card ι) = univ :=
  orderPrefix_eq_univ σ le_rfl

/-- Prefixes increase with their length. -/
theorem orderPrefix_mono (σ : ι ≃ Fin (Fintype.card ι)) : Monotone (orderPrefix σ) := by
  intro k l h i hi
  exact (mem_orderPrefix σ l i).mpr (lt_of_lt_of_le (mem_orderPrefix σ k i |>.mp hi) h)

/-- Extending a prefix by one position inserts precisely the player in that position. -/
theorem orderPrefix_succ [DecidableEq ι] (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ}
    (hk : k < Fintype.card ι) :
    orderPrefix σ (k + 1) = insert (σ.symm ⟨k, hk⟩) (orderPrefix σ k) := by
  ext i
  simp only [mem_orderPrefix, mem_insert, Equiv.eq_symm_apply, Fin.ext_iff]
  omega

/-- A prefix has its stated length, capped at the number of players. -/
@[simp]
theorem card_orderPrefix (σ : ι ≃ Fin (Fintype.card ι)) (k : ℕ) :
    #(orderPrefix σ k) = min k (Fintype.card ι) := by
  calc
    #(orderPrefix σ k) = #{j : Fin (Fintype.card ι) | j.val < k} :=
      card_equiv σ (by simp)
    _ = min k (Fintype.card ι) := by rw [Fin.card_filter_val_lt, min_comm]

/-- A coalition closed under earlier positions is the prefix of its own cardinality. -/
theorem orderPrefix_card_eq_self (σ : ι ≃ Fin (Fintype.card ι)) (U : Finset ι)
    (hU : ∀ i ∈ U, ∀ j, σ j < σ i → j ∈ U) : orderPrefix σ U.card = U := by
  let : LinearOrder ι := LinearOrder.lift' σ σ.injective
  -- The lifted order compares positions under `σ`, making it an order isomorphism.
  let e : ι ≃o Fin (Fintype.card ι) := { σ with map_rel_iff' := Iff.rfl }
  have he := U.image_orderIso_eq_filter_lt e (fun a b hab hb ↦ by
    rcases lt_or_eq_of_le hab with hab | rfl
    · exact hU b hb a hab
    · exact hb)
  ext i
  have hi := congrArg (fun V ↦ e i ∈ V) he
  simpa [e] using hi.symm

/-- The predecessors of a player in an order, excluding that player. -/
def predecessors (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Finset ι :=
  orderPrefix σ (σ i).val

/-- The predecessor coalition is the prefix ending just before the player. -/
theorem predecessors_eq_orderPrefix (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    predecessors σ i = orderPrefix σ (σ i).val := (rfl)

/-- The number of predecessors is the player's position. -/
@[simp]
theorem card_predecessors (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    #(predecessors σ i) = (σ i).val := by
  rw [predecessors_eq_orderPrefix, card_orderPrefix, min_eq_left (σ i).isLt.le]

/-- Predecessors are exactly the players in strictly earlier positions. -/
@[simp]
theorem mem_predecessors (σ : ι ≃ Fin (Fintype.card ι)) (i j : ι) :
    j ∈ predecessors σ i ↔ σ j < σ i := by
  simp [predecessors_eq_orderPrefix]

/-- The predecessors of the player in position `k` form the prefix of length `k`. -/
@[simp]
theorem predecessors_symm_apply (σ : ι ≃ Fin (Fintype.card ι)) (k : Fin (Fintype.card ι)) :
    predecessors σ (σ.symm k) = orderPrefix σ k.val := by
  simp [predecessors_eq_orderPrefix]

/-- Inserting a player into its predecessors gives the prefix ending at that player. -/
theorem insert_predecessors [DecidableEq ι] (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    insert i (predecessors σ i) = orderPrefix σ ((σ i).val + 1) := by
  simpa [predecessors_eq_orderPrefix] using (orderPrefix_succ σ (σ i).isLt).symm

/-- The marginal payoff to a player is its contribution to the coalition of its predecessors. -/
def marginalVector [DecidableEq ι] (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : ℝ :=
  v (insert i (predecessors σ i)) - v (predecessors σ i)

variable [DecidableEq ι]

/-- The defining marginal-contribution formula. -/
theorem marginalVector_apply (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    marginalVector v σ i = v (insert i (predecessors σ i)) - v (predecessors σ i) := (rfl)

/-- Consecutive prefix worths differ by the marginal payoff of the newly inserted player. -/
theorem marginalVector_symm_apply (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι))
    (k : Fin (Fintype.card ι)) :
    marginalVector v σ (σ.symm k) = v (orderPrefix σ (k.val + 1)) - v (orderPrefix σ k.val) := by
  rw [marginalVector_apply, insert_predecessors, predecessors_symm_apply]
  simp

/-- Marginal payoffs telescope over every prefix, without normalizing the empty worth. -/
theorem sum_orderPrefix_marginalVector (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) (k : ℕ) :
    ∑ i ∈ orderPrefix σ k, marginalVector v σ i = v (orderPrefix σ k) - v ∅ := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hkn : k < Fintype.card ι
    · have hnot : σ.symm ⟨k, hkn⟩ ∉ orderPrefix σ k := by simp
      rw [orderPrefix_succ σ hkn, sum_insert hnot, marginalVector_symm_apply,
        ih, ← orderPrefix_succ σ hkn]
      ring
    · have hk : Fintype.card ι ≤ k := by omega
      simpa only [orderPrefix_eq_univ σ hk,
        orderPrefix_eq_univ σ (Nat.le_succ_of_le hk)] using ih

/-- Marginal payoffs telescope over any coalition closed under earlier positions,
without normalizing the empty worth. -/
theorem sum_marginalVector_of_forall_lt (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) (U : Finset ι)
    (hU : ∀ i ∈ U, ∀ j, σ j < σ i → j ∈ U) :
    ∑ i ∈ U, marginalVector v σ i = v U - v ∅ := by
  simpa only [orderPrefix_card_eq_self σ U hU] using
    sum_orderPrefix_marginalVector v σ U.card

/-- The sum of the marginal vector is the grand worth minus the empty worth. -/
theorem sum_marginalVector (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    ∑ i, marginalVector v σ i = v univ - v ∅ := by
  simpa using sum_orderPrefix_marginalVector v σ (Fintype.card ι)

/-- A predecessor coalition receives its worth minus the empty worth from the marginal vector. -/
theorem sum_predecessors_marginalVector (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    ∑ j ∈ predecessors σ i, marginalVector v σ j = v (predecessors σ i) - v ∅ := by
  simpa only [predecessors_eq_orderPrefix] using
    sum_orderPrefix_marginalVector v σ (σ i).val

/-- The marginal vector of the zero worth function is zero. -/
@[simp]
theorem marginalVector_zero (σ : ι ≃ Fin (Fintype.card ι)) : marginalVector 0 σ = 0 := by
  ext i
  simp [marginalVector_apply]

/-- Marginal vectors preserve addition of worth functions. -/
@[simp]
theorem marginalVector_add (v w : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector (v + w) σ = marginalVector v σ + marginalVector w σ := by
  ext i
  simp only [marginalVector_apply, Pi.add_apply]
  ring

/-- Marginal vectors preserve scalar multiplication of worth functions. -/
@[simp]
theorem marginalVector_smul (c : ℝ) (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector (c • v) σ = c • marginalVector v σ := by
  ext i
  simp [marginalVector_apply, mul_sub]

/-- An additive worth function has the same marginal vector in every order. -/
@[simp]
theorem marginalVector_fun_sum_eq_self (a : ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector (fun S ↦ ∑ i ∈ S, a i) σ = a := by
  ext i
  simp [marginalVector_apply]

end TauCeti
