/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Dominating one finite family by another

Let `e : ι → α` and `e' : κ → α` be finite families in a linear order. This file compares two
ways of saying that `e'` dominates `e`:

* there is an injection `σ : ι → κ` with `e i ≤ e' (σ i)` for every `i`;
* for every threshold `a`, at least as many members of `e'` as of `e` are `≥ a`.

The first implies the second because `σ` carries the members of `e` above `a` injectively to
members of `e'` above `a`. Conversely, Hall's marriage theorem applies to the relation
`e i ≤ e' j`: a finite set `A` of indices of `e` with least value `e i₀` is related to every `j`
with `e i₀ ≤ e' j`, and there are at least `#A` of these by the counting condition at `e i₀`.

When both families are sorted in decreasing order and indexed by `Fin s` and `Fin t`, the counting
condition says that the `i`-th largest member of `e` is at most the `i`-th largest member of `e'`,
and in particular that `s ≤ t` as soon as `s` is nonzero. Applied to the elementary divisors of
finitely generated torsion modules over a discrete valuation ring, these are the comparisons of
`s(N) ≤ s(M)` and of `d_i(N) ≤ d_i(M)` for a submodule `N` of `M`.

## Main results

* `Fintype.exists_injective_forall_le_iff_forall_card_le`: a dominating injection exists exactly
  when the counting condition holds.
* `Fin.exists_lt_and_le_of_forall_card_le`: for decreasing families on `Fin s` and `Fin t`
  satisfying the counting condition, every index `i < s` is also `< t`, and the `i`-th members
  compare.
-/

public section

open Finset Function

variable {α : Type*} [LinearOrder α]

/-- **Domination of finite families.** For finite families `e : ι → α` and `e' : κ → α` in a
linear order, there is an injection `σ : ι → κ` with `e i ≤ e' (σ i)` for every `i` exactly when,
for every threshold `a`, at least as many members of `e'` as of `e` are at least `a`. -/
theorem Fintype.exists_injective_forall_le_iff_forall_card_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : ι → α) (e' : κ → α) :
    (∃ σ : ι → κ, Injective σ ∧ ∀ i, e i ≤ e' (σ i)) ↔
      ∀ a, #{i | a ≤ e i} ≤ #{j | a ≤ e' j} := by
  constructor
  · rintro ⟨σ, hσ, hle⟩ a
    refine card_le_card_of_injOn σ (fun i hi ↦ ?_) hσ.injOn
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi ⊢
    exact hi.trans (hle i)
  · intro h
    refine (Fintype.all_card_le_filter_rel_iff_exists_injective fun i j ↦ e i ≤ e' j).mp
      fun A ↦ ?_
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    -- `A` is related to every `j` lying above its least value `e i₀`.
    obtain ⟨i₀, hi₀, hmin⟩ := A.exists_min_image e hA
    calc #A ≤ #{i | e i₀ ≤ e i} :=
          card_le_card fun i hi ↦ by simpa using hmin i hi
      _ ≤ #{j | e i₀ ≤ e' j} := h (e i₀)
      _ ≤ #{j | ∃ i ∈ A, e i ≤ e' j} :=
          card_le_card fun j hj ↦ by
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact ⟨i₀, hi₀, hj⟩

/-- **Domination of sorted families.** Let `e : Fin s → α` and `e' : Fin t → α` be decreasing,
and suppose that for every threshold `a` at least as many members of `e'` as of `e` are at least
`a`. Then every index `i < s` satisfies `i < t`, and the `i`-th member of `e` is at most the `i`-th
member of `e'`. -/
theorem Fin.exists_lt_and_le_of_forall_card_le {s t : ℕ} {e : Fin s → α} {e' : Fin t → α}
    (he : Antitone e) (he' : Antitone e') (h : ∀ a, #{i | a ≤ e i} ≤ #{j | a ≤ e' j})
    (i : Fin s) : ∃ hi : (i : ℕ) < t, e i ≤ e' ⟨i, hi⟩ := by
  by_contra hcon
  push Not at hcon
  -- The members `e 0, …, e i` are all at least `e i`, so at least `i + 1` members of `e'` are.
  have hcard : (i : ℕ) + 1 ≤ #{j | e i ≤ e' j} := by
    refine le_trans ?_ (h (e i))
    rw [← Fin.card_Iic i]
    exact card_le_card fun i' hi' ↦ by simpa using he (Finset.mem_Iic.mp hi')
  -- But a member `e' j` at least `e i` must have `j < i`: otherwise `e' j ≤ e' i < e i`.
  have hlt : #{j | e i ≤ e' j} ≤ (i : ℕ) := by
    refine (card_le_card_of_injOn (fun j : Fin t ↦ (j : ℕ)) (fun j hj ↦ ?_)
      Fin.val_injective.injOn).trans_eq (card_range _)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, coe_range, Set.mem_Iio] at hj ⊢
    by_contra hij
    push Not at hij
    have hit : (i : ℕ) < t := hij.trans_lt j.isLt
    exact (hj.trans (he' (Fin.le_iff_val_le_val.mpr hij : (⟨i, hit⟩ : Fin t) ≤ j))).not_gt
      (hcon hit)
  omega
