/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Data.Finset.Inversions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# A permutation with a single orbit has at least `n - 1` inversions

Let `σ` be a permutation of a finite type `α` with `n` elements all lying in one cycle, and let
`β : α → γ` be an injective map into a linear order. Then at least `n - 1` pairs `(x, y)` have their
order under `β` reversed by `σ`: `β x < β y` and `β (σ y) < β (σ x)`. For `α` itself linearly
ordered and `β = id` these pairs are the inversions `Finset.inversions σ Finset.univ`, so an
`n`-cycle of `Fin n` has at least `n - 1` inversions; the cycle `(0 1 ⋯ n-1)` shows that the bound
is attained.

The proof counts, for each threshold `1 ≤ t < n`, an element `x` whose rank (the number of
elements below it) is less than `t` while the rank of `σ x` is at least `t`; such an element exists
because the set of elements of rank less than `t` is neither empty nor everything, so it is not
stable under `σ`. The rank rises by at most the number of reversed pairs starting at `x`.

The bound enters lower bounds for the number of order reversals that occur while a configuration
of points is moved to a cyclically relabelled copy of itself, as in Viehmann's count of the chart
index sets of extended semi-modules.

## Main results

* `Equiv.Perm.card_sub_one_le_card_filter_lt_and_lt`: a permutation with a single orbit reverses
  the order of at least `n - 1` pairs under any injective map into a linear order.
* `Equiv.Perm.card_sub_one_le_card_univ_inversions`: a permutation of a finite linear order with a
  single orbit has at least `n - 1` inversions.
-/

public section

open Finset Function

namespace Equiv.Perm

variable {α γ : Type*} [Fintype α] [LinearOrder γ]

/-- The rank of `σ x`, the number of elements whose image under `β` lies below `β (σ x)`, exceeds
that of `x` by at most the number of pairs `(x, y)` whose order `σ` reverses. -/
private theorem card_filter_lt_apply_sub_le {β : α → γ} (hβ : Injective β) (σ : Perm α) (x : α) :
    #{y | β y < β (σ x)} - #{y | β y < β x} ≤ #{y | β x < β y ∧ β (σ y) < β (σ x)} := by
  classical
  rw [← Finset.card_equiv σ (s := {y | β (σ y) < β (σ x)}) (by simp), tsub_le_iff_right]
  refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
  rcases lt_trichotomy (β y) (β x) with hlt | heq | hgt
  · exact Or.inr hlt
  · exact absurd hy (by rw [hβ heq]; exact lt_irrefl _)
  · exact Or.inl ⟨hgt, hy⟩

/-- For a permutation with a single orbit and each threshold `1 ≤ t < card α`, some element has
rank below `t` while its image has rank at least `t`: otherwise the elements of rank below `t`
would be stable under `σ`, and the orbit of the least element could not reach the greatest. -/
private theorem exists_card_filter_lt_lt_le {β : α → γ} (hβ : Injective β) {σ : Perm α}
    (hσ : ∀ x y, σ.SameCycle x y) {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < Fintype.card α) :
    ∃ x, #{y | β y < β x} < t ∧ t ≤ #{y | β y < β (σ x)} := by
  classical
  have hne : (univ : Finset α).Nonempty := univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image univ β hne
  obtain ⟨y₀, -, hy₀⟩ := exists_max_image univ β hne
  have hx₀' : #{y | β y < β x₀} = 0 := by
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_lt]
    exact fun y => hx₀ y (mem_univ y)
  have hy₀' : #{y | β y < β y₀} = Fintype.card α - 1 := by
    have : ({y | β y < β y₀} : Finset α) = univ.erase y₀ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun h hy => (hy ▸ h).false, fun hy =>
        lt_of_le_of_ne (hy₀ y (mem_univ y)) (hβ.ne hy)⟩
    rw [this, card_erase_of_mem (mem_univ y₀), card_univ]
  by_contra! hstable
  obtain ⟨k, hk⟩ := (hσ x₀ y₀).exists_nat_pow_eq
  have hpow (k : ℕ) : #{y | β y < β ((σ ^ k) x₀)} < t := by
    induction k with
    | zero => rw [pow_zero, one_apply, hx₀']; omega
    | succ k ih => simpa only [pow_succ', mul_apply] using hstable _ ih
  have := hpow k
  rw [hk, hy₀'] at this
  omega

/-- A permutation `σ` of a finite type whose elements all lie in one cycle reverses the order of at
least `card α - 1` pairs under an injective map `β` into a linear order: there are at least that
many pairs `(x, y)` with `β x < β y` and `β (σ y) < β (σ x)`. -/
theorem card_sub_one_le_card_filter_lt_and_lt {β : α → γ} (hβ : Injective β) {σ : Perm α}
    (hσ : ∀ x y, σ.SameCycle x y) :
    Fintype.card α - 1 ≤ #{p : α × α | β p.1 < β p.2 ∧ β (σ p.2) < β (σ p.1)} := by
  classical
  -- The rank of `x` is the number of elements below it. Count, for each threshold, an element
  -- whose rank crosses it under `σ`, and bound the rise in rank by the reversed pairs.
  set rank : α → ℕ := fun x => #{y | β y < β x}
  calc Fintype.card α - 1 = ∑ _t ∈ Ico 1 (Fintype.card α), 1 := by simp
    _ ≤ ∑ t ∈ Ico 1 (Fintype.card α), #{x | rank x < t ∧ t ≤ rank (σ x)} := by
      refine sum_le_sum fun t ht => ?_
      rw [mem_Ico] at ht
      obtain ⟨x, hx⟩ := exists_card_filter_lt_lt_le hβ hσ ht.1 ht.2
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
    _ = ∑ x, #{t ∈ Ico 1 (Fintype.card α) | rank x < t ∧ t ≤ rank (σ x)} := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ x, (rank (σ x) - rank x) := by
      refine sum_le_sum fun x _ => ?_
      rw [← Nat.card_Ioc]
      exact card_le_card fun t ht => by
        simp only [mem_filter, mem_Ioc] at ht ⊢
        exact ⟨ht.2.1, ht.2.2⟩
    _ ≤ ∑ x, #{y | β x < β y ∧ β (σ y) < β (σ x)} :=
      sum_le_sum fun x _ => card_filter_lt_apply_sub_le hβ σ x
    _ = #{p : α × α | β p.1 < β p.2 ∧ β (σ p.2) < β (σ p.1)} := by
      simp only [card_filter]
      rw [← univ_product_univ, sum_product]

/-- A permutation of a finite linear order whose elements all lie in one cycle has at least
`card α - 1` inversions. -/
theorem card_sub_one_le_card_univ_inversions {α : Type*} [Fintype α] [LinearOrder α]
    {σ : Perm α} (hσ : ∀ x y, σ.SameCycle x y) :
    Fintype.card α - 1 ≤ #(univ.inversions σ) := by
  rw [inversions_univ]
  exact card_sub_one_le_card_filter_lt_and_lt injective_id hσ

end Equiv.Perm
