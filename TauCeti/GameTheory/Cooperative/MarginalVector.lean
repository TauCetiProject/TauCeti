/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
import TauCeti.Data.Fintype.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import TauCeti.Data.Fintype.Fiber.Basic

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

For a player `i` outside a coalition `S`, exactly `|S|! * (n - 1 - |S|)!` orders have `S` as the
predecessors of `i`, where `n` is the number of players (`card_filter_predecessors_eq`).

The marginal-vector convention is that of L. S. Shapley, *Notes on n-person games VII: cores of
convex games*, RAND RM-4571-PR (1965), Section 2.3, equations (9)–(10).
-/

public section

namespace TauCeti

open Finset
open scoped Nat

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

/-- A payoff vector is the marginal vector of an order exactly when every prefix receives
its worth minus the empty worth. Consecutive prefix sums determine each player's payoff. -/
theorem eq_marginalVector_iff_sum_orderPrefix_eq (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) (x : ι → ℝ) :
    x = marginalVector v σ ↔
      ∀ k, ∑ i ∈ orderPrefix σ k, x i = v (orderPrefix σ k) - v ∅ := by
  constructor
  · rintro rfl
    exact sum_orderPrefix_marginalVector v σ
  · intro h
    ext i
    have hprev := h (σ i).val
    have hnext := h ((σ i).val + 1)
    have hs : ∑ j ∈ orderPrefix σ ((σ i).val + 1), x j =
        x i + ∑ j ∈ orderPrefix σ (σ i).val, x j := by
      rw [orderPrefix_succ σ (σ i).isLt, Equiv.symm_apply_apply, sum_insert (by simp)]
    rw [hs] at hnext
    rw [marginalVector_apply, insert_predecessors, predecessors_eq_orderPrefix]
    linarith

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

/-- Marginal vectors preserve negation of worth functions. -/
@[simp]
theorem marginalVector_neg (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector (-v) σ = -marginalVector v σ := by
  ext i
  simp only [marginalVector_apply, Pi.neg_apply]
  ring

/-- Marginal vectors preserve subtraction of worth functions. -/
@[simp]
theorem marginalVector_sub (v w : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector (v - w) σ = marginalVector v σ - marginalVector w σ := by
  ext i
  simp only [marginalVector_apply, Pi.sub_apply]
  ring

/-- An additive worth function has the same marginal vector in every order. -/
@[simp]
theorem marginalVector_fun_sum_eq_self (a : ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector (fun S ↦ ∑ i ∈ S, a i) σ = a := by
  ext i
  simp [marginalVector_apply]

/-! ### Counting orders -/

/-- The label of the player `j` relative to the player `i` and the coalition `S`: `lt` on `S`,
`eq` at `i` and `gt` elsewhere. -/
private def blockLabel (i : ι) (S : Finset ι) (j : ι) : Ordering :=
  if j ∈ S then .lt else if j = i then .eq else .gt

/-- For `i ∉ S`, the fibers of `blockLabel i S` over `lt`, `eq` and `gt` have sizes `|S|`, `1`
and `n - 1 - |S|`. -/
private theorem card_filter_blockLabel_eq {i : ι} {S : Finset ι} (hi : i ∉ S) (c : Ordering) :
    #{j | blockLabel i S j = c} =
      match c with
      | .lt => #S
      | .eq => 1
      | .gt => Fintype.card ι - 1 - #S := by
  cases c
  · have h : ({j | blockLabel i S j = Ordering.lt} : Finset ι) = S := by
      ext j
      rw [mem_filter_univ, blockLabel]
      by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp [hj, hji]
    rw [h]
  · have h : ({j | blockLabel i S j = Ordering.eq} : Finset ι) = {i} := by
      ext j
      rw [mem_filter_univ, blockLabel]
      by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp_all
    rw [h, card_singleton]
  · have h : ({j | blockLabel i S j = Ordering.gt} : Finset ι) = (insert i S)ᶜ := by
      ext j
      rw [mem_filter_univ, blockLabel]
      by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp_all
    rw [h, card_compl, card_insert_of_notMem hi]
    dsimp only
    omega

/-- For `i ∉ S`, the predecessors of `i` in `σ` are exactly `S` when `σ` places the players of
`S` before position `|S|`, the player `i` at position `|S|`, and the others after it. -/
private theorem predecessors_eq_iff_compare {i : ι} {S : Finset ι} (hi : i ∉ S)
    (σ : ι ≃ Fin (Fintype.card ι)) {s : Fin (Fintype.card ι)} (hs : (s : ℕ) = #S) :
    predecessors σ i = S ↔
      ∀ j, compare (σ j) s = blockLabel i S j := by
  constructor
  · intro h j
    have hσi : σ i = s := Fin.ext (by rw [hs, ← card_predecessors σ i, h])
    have hmem : j ∈ S ↔ σ j < σ i := by rw [← h, mem_predecessors]
    rw [← hσi, blockLabel]
    rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
    · simp [hmem.mpr hlt, compare_lt_iff_lt, hlt]
    · simp [σ.injective heq, hi]
    · have hj : j ∉ S := fun hj ↦ lt_asymm hgt (hmem.mp hj)
      have hji : j ≠ i := fun e ↦ by simp [e] at hgt
      simp [hj, hji, compare_gt_iff_gt, hgt]
  · intro h
    have hσi : σ i = s := by simpa [blockLabel, hi] using h i
    ext j
    rw [mem_predecessors, hσi, ← compare_lt_iff_lt, h j, blockLabel]
    by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp [hj, hji]

/-- For `i ∉ S`, the number of orders in which the predecessors of `i` are exactly `S` is
`|S|! * (n - 1 - |S|)!`, where `n` is the number of players. -/
theorem card_filter_predecessors_eq {i : ι} {S : Finset ι} (hi : i ∉ S) :
    #{σ : ι ≃ Fin (Fintype.card ι) | predecessors σ i = S} =
      (#S)! * (Fintype.card ι - 1 - #S)! := by
  have hS : #S < Fintype.card ι := by
    have := card_le_univ (insert i S)
    rw [card_insert_of_notMem hi] at this
    omega
  set s : Fin (Fintype.card ι) := ⟨#S, hS⟩
  -- Label the players by their block and the positions by their comparison with `s`: the
  -- orders in question are the bijections respecting these labels, whose blocks have the same
  -- sizes on both sides.
  have hL (c : Ordering) : (univ.val.map (blockLabel i S)).count c = match c with
      | .lt => #S
      | .eq => 1
      | .gt => Fintype.card ι - 1 - #S := by
    rw [← Function.occCount_eq_count_map_univ, Function.occCount_eq_card_filter,
      card_filter_blockLabel_eq hi]
  have hg : univ.val.map (compare · s) = univ.val.map (blockLabel i S) := by
    refine Multiset.ext.mpr fun c ↦ ?_
    rw [hL, ← Function.occCount_eq_count_map_univ, Function.occCount_eq_card_filter]
    cases c
    · rw [show ({k | compare k s = .lt} : Finset _) = Iio s by ext; simp [compare_lt_iff_lt],
        Fin.card_Iio]
    · rw [show ({k | compare k s = .eq} : Finset _) = {s} by ext; simp, card_singleton]
    · rw [show ({k | compare k s = .gt} : Finset _) = Ioi s by ext; simp [compare_gt_iff_gt],
        Fin.card_Ioi]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr <| Equiv.subtypeEquivRight fun σ ↦
      predecessors_eq_iff_compare hi σ (s := s) rfl,
    Nat.card_subtype_equiv_of_map_univ_eq rfl hg,
    prod_subset (subset_univ _) fun c _ hc ↦ by
      rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hc), Nat.factorial_zero]]
  rw [show (univ : Finset Ordering) = {.lt, .eq, .gt} by decide]
  simp [hL]

end TauCeti
