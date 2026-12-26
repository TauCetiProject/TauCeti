/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic
public import TauCeti.Data.Finset.Finsupp
public import TauCeti.Data.Finsupp.Multiset
public import Mathlib.Data.Set.Countable

/-!
# Finiteness of rooted trees of bounded order

Removing the root of a tree of order `n + 1` gives a multiset of children of total order `n`.
Their multiplicities form a weighted antidiagonal on the trees of order at most `n`, so
induction gives finiteness of every order class. In particular there are countably many rooted
trees.
-/

public section

namespace TauCeti.ButcherTree

open Finset

noncomputable section

/-- The order of a rooted tree as a positive weight. -/
def orderPNat (t : ButcherTree) : ℕ+ := ⟨t.order, t.one_le_order⟩

@[simp] theorem coe_orderPNat (t : ButcherTree) : (t.orderPNat : ℕ) = t.order := (rfl)

/-- A tree of order `n + 1` is specified by the multiplicities of its root children, with
weighted sum `n`. Any finite set containing all trees of order at most `n` suffices. -/
def childMultiplicityEquiv {n : ℕ} {s : Finset ButcherTree}
    (hs : ∀ t : ButcherTree, t.order ≤ n → t ∈ s) :
    ↥(s.weightedFinsuppAntidiag orderPNat n) ≃ {t : ButcherTree // t.order = n + 1} := by
  let e : Multiset ButcherTree ≃ ButcherTree := ⟨node, children, children_node, node_children⟩
  refine (Multiset.toFinsupp.symm.toEquiv.trans e).subtypeEquiv fun l ↦ ?_
  suffices (l.support ⊆ s ∧ ∑ t ∈ s, (orderPNat t : ℕ) * l t = n) ↔
      (l.toMultiset.map order).sum = n by
    simpa [e, add_comm 1, mem_weightedFinsuppAntidiag] using this
  have hsum (hl : l.support ⊆ s) :
      (l.toMultiset.map order).sum = ∑ t ∈ s, (orderPNat t : ℕ) * l t := by
    rw [Finsupp.sum_map_toMultiset, Finsupp.sum_of_support_subset l hl _ (by simp)]
    simp [mul_comm]
  constructor
  · rintro ⟨hl, h⟩
    exact (hsum hl).trans h
  · intro h
    have hl : l.support ⊆ s := fun t ht ↦ hs t <| h ▸ Multiset.le_sum_of_mem
      (Multiset.mem_map_of_mem order ((Finsupp.mem_toMultiset l t).mpr ht))
    exact ⟨hl, (hsum hl).symm.trans h⟩

@[simp] theorem childMultiplicityEquiv_apply_val {n : ℕ} {s : Finset ButcherTree}
    (hs : ∀ t : ButcherTree, t.order ≤ n → t ∈ s) (l : s.weightedFinsuppAntidiag orderPNat n) :
    (childMultiplicityEquiv hs l).val = node l.val.toMultiset := (rfl)

@[simp] theorem childMultiplicityEquiv_symm_apply_val {n : ℕ} {s : Finset ButcherTree}
    (hs : ∀ t : ButcherTree, t.order ≤ n → t ∈ s) (t : {t : ButcherTree // t.order = n + 1}) :
    ((childMultiplicityEquiv hs).symm t).val = t.val.children.toFinsupp := (rfl)

/-- Only finitely many rooted trees have order at most `n`. -/
theorem finite_setOf_order_le (n : ℕ) : {t : ButcherTree | t.order ≤ n}.Finite := by
  induction n with
  | zero =>
    refine Set.finite_empty.subset fun t ht ↦ ?_
    exact False.elim (Nat.not_lt_of_le ht t.one_le_order)
  | succ n ih =>
    have he : {t : ButcherTree | t.order = n + 1}.Finite := by
      apply Set.finite_coe_iff.mp
      exact Finite.of_equiv _ (childMultiplicityEquiv fun t ht ↦ ih.mem_toFinset.mpr ht)
    exact (ih.union he).subset fun t ht ↦ (Nat.lt_or_eq_of_le ht).imp_left Nat.le_of_lt_succ

/-- There are countably many rooted trees: finitely many of each order. -/
instance : Countable ButcherTree :=
  Set.countable_univ_iff.mp <|
    (Set.countable_iUnion fun n ↦ (finite_setOf_order_le n).countable).mono
      fun t _ ↦ Set.mem_iUnion.mpr ⟨t.order, le_refl t.order⟩

/-- Each order gives a finite index type for the corresponding terms of a B-series. -/
instance finite_order_eq (n : ℕ) : Finite {t : ButcherTree // t.order = n} :=
  ((finite_setOf_order_le n).subset (t := {t : ButcherTree | t.order = n})
    fun _ ht ↦ le_of_eq ht).to_subtype

end

end TauCeti.ButcherTree
