/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import TauCeti.Data.Fintype.Fiber

/-!
# Orders of the players and marginal vectors

An order of the finitely many players `ι` of a cooperative game is a bijection
`σ : ι ≃ Fin (Fintype.card ι)`, where `σ i` is the position of the player `i`. The players
placed before `i` form the coalition `σ.predecessors i`. For a set function
`v : Finset ι → ℝ`, the marginal vector `TauCeti.marginalVector v σ` pays each player its
marginal contribution `v (insert i P) - v P` to the coalition `P` of its predecessors: it is the
payoff that results when the players arrive in the order `σ` and each is paid what it adds.

Marginal vectors are the vertices of the core of a convex game, and the Shapley value is their
average over all orders. This file develops what both uses need:

* `TauCeti.card_filter_predecessors_eq`: for `i ∉ S`, the number of orders in which the
  predecessors of `i` are exactly `S` is `|S|! * (n - 1 - |S|)!`, where `n` is the number of
  players;
* `TauCeti.sum_filter_val_lt_marginalVector`: the payments to the players in the first `k`
  positions telescope to `v P - v ∅`, where `P` is the coalition of those players; in particular
  the marginal vector distributes `v univ - v ∅` (`TauCeti.sum_marginalVector`);
* `marginalVector v σ` is linear in `v` (`TauCeti.marginalVector_add`,
  `TauCeti.marginalVector_smul`), and equals `a` for the additive set function
  `S ↦ ∑ i ∈ S, a i` (`TauCeti.marginalVector_finsetSum`).

## References

* L. S. Shapley, *Notes on n-person games VII: cores of convex games*,
  RAND memorandum RM-4571-PR (1965), §2.3, (9)–(10).
-/

public section

open Finset
open scoped Nat

variable {ι : Type*} [Fintype ι]

namespace Equiv

/-- The players that precede `i` in the order `σ`, that is, the players placed before `i`. -/
def predecessors (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Finset ι :=
  {j | σ j < σ i}

@[simp]
theorem mem_predecessors {σ : ι ≃ Fin (Fintype.card ι)} {i j : ι} :
    j ∈ σ.predecessors i ↔ σ j < σ i := by
  simp [predecessors]

theorem notMem_predecessors_self (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    i ∉ σ.predecessors i := by
  simp

/-- A player has as many predecessors as its position. -/
@[simp]
theorem card_predecessors (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    #(σ.predecessors i) = σ i := by
  rw [card_equiv σ (t := Iio (σ i)) (by simp), Fin.card_Iio]

end Equiv

namespace TauCeti

variable [DecidableEq ι]

/-- The marginal vector of the order `σ` for the set function `v`: each player `i` receives its
marginal contribution `v (insert i P) - v P` to the coalition `P` of its predecessors. -/
def marginalVector (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) : ι → ℝ :=
  fun i ↦ v (insert i (σ.predecessors i)) - v (σ.predecessors i)

@[simp]
theorem marginalVector_apply (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    marginalVector v σ i = v (insert i (σ.predecessors i)) - v (σ.predecessors i) :=
  (rfl)

/-! ### Linearity -/

section Linear

variable (σ : ι ≃ Fin (Fintype.card ι))

@[simp]
theorem marginalVector_zero : marginalVector 0 σ = 0 := by
  ext; simp

@[simp]
theorem marginalVector_add (v w : Finset ι → ℝ) :
    marginalVector (v + w) σ = marginalVector v σ + marginalVector w σ := by
  ext
  simp only [marginalVector_apply, Pi.add_apply]
  ring

@[simp]
theorem marginalVector_smul (c : ℝ) (v : Finset ι → ℝ) :
    marginalVector (c • v) σ = c • marginalVector v σ := by
  ext; simp [mul_sub]

@[simp]
theorem marginalVector_neg (v : Finset ι → ℝ) :
    marginalVector (-v) σ = -marginalVector v σ := by
  ext
  simp only [marginalVector_apply, Pi.neg_apply]
  ring

@[simp]
theorem marginalVector_sub (v w : Finset ι → ℝ) :
    marginalVector (v - w) σ = marginalVector v σ - marginalVector w σ := by
  ext
  simp only [marginalVector_apply, Pi.sub_apply]
  ring

/-- The marginal vector of the additive set function `S ↦ ∑ i ∈ S, a i` is `a`, for every
order. -/
@[simp]
theorem marginalVector_finsetSum (a : ι → ℝ) :
    marginalVector (fun S ↦ ∑ i ∈ S, a i) σ = a := by
  ext i
  simp [sum_insert (σ.notMem_predecessors_self i)]

end Linear

/-! ### Telescoping -/

/-- **Telescoping.** The marginal contributions of the players in the first `k` positions of `σ`
add up to the worth of their coalition minus the worth of the empty coalition. -/
theorem sum_filter_val_lt_marginalVector (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) :
    ∑ i ∈ {i | (σ i : ℕ) < k}, marginalVector v σ i = v {i | (σ i : ℕ) < k} - v ∅ := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < Fintype.card ι
    · -- The player in position `k` joins the coalition of the first `k` players, which is
      -- exactly the coalition of its predecessors.
      set j := σ.symm ⟨k, hk⟩
      have hσj : (σ j : ℕ) = k := by simp [j]
      have hP : ({i | (σ i : ℕ) < k + 1} : Finset ι) =
          insert j ({i | (σ i : ℕ) < k} : Finset ι) := by
        ext i
        have hij : i = j ↔ (σ i : ℕ) = k := by rw [← hσj, Fin.val_inj, σ.injective.eq_iff]
        simp only [mem_filter, mem_univ, true_and, mem_insert, hij]
        omega
      have hpred : σ.predecessors j = ({i | (σ i : ℕ) < k} : Finset ι) := by
        ext i
        simp only [Equiv.mem_predecessors, mem_filter, mem_univ, true_and, Fin.lt_def, hσj]
      rw [hP, sum_insert (by simp [hσj]), ih, marginalVector_apply, hpred]
      ring
    · have hP : ({i | (σ i : ℕ) < k + 1} : Finset ι) = ({i | (σ i : ℕ) < k} : Finset ι) := by
        ext i
        have := (σ i).isLt
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [hP, ih]

/-- The marginal contributions of the predecessors of `i` add up to the worth of their
coalition minus the worth of the empty coalition. -/
theorem sum_predecessors_marginalVector (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι))
    (i : ι) :
    ∑ j ∈ σ.predecessors i, marginalVector v σ j = v (σ.predecessors i) - v ∅ := by
  have h : σ.predecessors i = ({j | (σ j : ℕ) < σ i} : Finset ι) := by
    ext j
    simp only [Equiv.mem_predecessors, mem_filter, mem_univ, true_and, Fin.lt_def]
  rw [h, sum_filter_val_lt_marginalVector]

/-- **Efficiency of marginal vectors.** A marginal vector distributes the worth of the grand
coalition minus the worth of the empty coalition. -/
theorem sum_marginalVector (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    ∑ i, marginalVector v σ i = v univ - v ∅ := by
  have h : ({i | (σ i : ℕ) < Fintype.card ι} : Finset ι) = univ := by
    ext i
    simp
  rw [← h, sum_filter_val_lt_marginalVector]

/-! ### Counting orders -/

/-- Labelling the players of `S` by `lt`, the player `i ∉ S` by `eq` and the others by `gt`
gives fibers of sizes `|S|`, `1` and `n - 1 - |S|`. -/
private theorem card_filter_ite_eq {i : ι} {S : Finset ι} (hi : i ∉ S) (c : Ordering) :
    #{j | (if j ∈ S then .lt else if j = i then .eq else .gt) = c} =
      match c with
      | .lt => #S
      | .eq => 1
      | .gt => Fintype.card ι - 1 - #S := by
  cases c
  · have h : ({j | (if j ∈ S then .lt else if j = i then .eq else .gt) = Ordering.lt} :
        Finset ι) = S := by
      ext j
      by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp [hj, hji]
    rw [h]
  · have h : ({j | (if j ∈ S then .lt else if j = i then .eq else .gt) = Ordering.eq} :
        Finset ι) = {i} := by
      ext j
      by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp_all
    rw [h, card_singleton]
  · have h : ({j | (if j ∈ S then .lt else if j = i then .eq else .gt) = Ordering.gt} :
        Finset ι) = (insert i S)ᶜ := by
      ext j
      by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp_all
    rw [h, card_compl, card_insert_of_notMem hi]
    dsimp only
    omega

/-- For `i ∉ S`, the predecessors of `i` in `σ` are exactly `S` when `σ` places the players of
`S` before position `|S|`, the player `i` at position `|S|`, and the others after it. -/
private theorem predecessors_eq_iff_compare {i : ι} {S : Finset ι} (hi : i ∉ S)
    (σ : ι ≃ Fin (Fintype.card ι)) {s : Fin (Fintype.card ι)} (hs : (s : ℕ) = #S) :
    σ.predecessors i = S ↔
      ∀ j, compare (σ j) s = if j ∈ S then .lt else if j = i then .eq else .gt := by
  constructor
  · intro h j
    have hσi : σ i = s := Fin.ext (by rw [hs, ← Equiv.card_predecessors, h])
    have hmem : j ∈ S ↔ σ j < σ i := by rw [← h, Equiv.mem_predecessors]
    rw [← hσi]
    rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
    · simp [hmem.mpr hlt, compare_lt_iff_lt, hlt]
    · simp [σ.injective heq, hi]
    · have hj : j ∉ S := fun hj ↦ lt_asymm hgt (hmem.mp hj)
      have hji : j ≠ i := fun e ↦ by simp [e] at hgt
      simp [hj, hji, compare_gt_iff_gt, hgt]
  · intro h
    have hσi : σ i = s := by simpa [hi] using h i
    ext j
    rw [Equiv.mem_predecessors, hσi, ← compare_lt_iff_lt, h j]
    by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp [hj, hji]

/-- For `i ∉ S`, the number of orders in which the predecessors of `i` are exactly `S` is
`|S|! * (n - 1 - |S|)!`, where `n` is the number of players. -/
theorem card_filter_predecessors_eq {i : ι} {S : Finset ι} (hi : i ∉ S) :
    #{σ : ι ≃ Fin (Fintype.card ι) | σ.predecessors i = S} =
      (#S)! * (Fintype.card ι - 1 - #S)! := by
  have hS : #S < Fintype.card ι := by
    have := card_le_univ (insert i S)
    rw [card_insert_of_notMem hi] at this
    omega
  set s : Fin (Fintype.card ι) := ⟨#S, hS⟩
  -- Label the players by their block and the positions by their comparison with `s`: the
  -- orders in question are the bijections respecting these labels, whose blocks have the same
  -- sizes on both sides.
  let f : ι → Ordering := fun j ↦ if j ∈ S then .lt else if j = i then .eq else .gt
  have hL (c : Ordering) : (univ.val.map f).count c = match c with
      | .lt => #S
      | .eq => 1
      | .gt => Fintype.card ι - 1 - #S := by
    rw [← Function.occCount_eq_count_map_univ, Function.occCount_eq_card_filter,
      card_filter_ite_eq hi]
  have hg : univ.val.map (compare · s) = univ.val.map f := Multiset.ext.mpr fun c ↦ by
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
