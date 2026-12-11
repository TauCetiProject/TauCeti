/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparisonTree.Complexity
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-!
# Binary insertion in comparison trees

Binary insertion locates an item's position among a sorted list of items using at most
`Nat.clog 2 (l.length + 1)` comparisons. Composing these insertions constructs a comparison
tree that sorts `n` items with depth at most the sum of `Nat.clog 2 i` for `1 ≤ i ≤ n`.
The list-valued trees work over every linear order, including inputs with ties; the final
permutation-valued tree returns the ranking on inputs with pairwise different values.

## Main definitions

* `TauCeti.CompTree.binaryInsertWithHeight`: binary insertion with an explicit comparison budget.
* `TauCeti.CompTree.binaryInsert`: insert an item into a sorted list by bisection.
* `TauCeti.CompTree.binaryInsertionSort`: sort a list by successive binary insertions.

## Main results

* `TauCeti.CompTree.depth_binaryInsert_le`: the logarithmic depth bound for one insertion.
* `TauCeti.CompTree.depth_binaryInsertionSort_le`: the sum of logarithmic insertion bounds.
* `TauCeti.CompTree.exists_solves_depth_le_of_perm_of_pairwise`: a list-valued tree that outputs
  all items sorted by each ranking of a set can be relabelled to output the ranking itself.
* `TauCeti.CompTree.exists_sorting_tree_depth_le`: a permutation-valued sorting tree with
  this depth bound for every number of items.

## References

* Carnegie Mellon University, *Algorithms* (15-451), Fall 2011, Lecture 6, §6.4.1:
  sorting by binary insertion (stated there for a power-of-two number of items).
-/

public section

namespace TauCeti.CompTree

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- Insert an item by bisection with a budget of `h` comparisons on every branch.
At height zero the item is prepended. For a sorted list `l`, insertion is sorted whenever
`l.length < 2 ^ h`. The explicit budget permits composing trees with a uniform depth bound. -/
def binaryInsertWithHeight : ℕ → Fin n → List (Fin n) → CompTree n (List (Fin n))
  | 0, a, l => .leaf (a :: l)
  | h + 1, a, l =>
    match l.drop (l.length / 2) with
    | [] => .leaf (a :: l)
    | b :: r => .node b a
      ((binaryInsertWithHeight h a r).map (fun s => l.take (l.length / 2) ++ b :: s))
      ((binaryInsertWithHeight h a (l.take (l.length / 2))).map (fun s => s ++ b :: r))

/-- Bounded binary insertion uses at most its comparison budget on every branch. -/
theorem depth_binaryInsertWithHeight_le (h : ℕ) (a : Fin n) (l : List (Fin n)) :
    (binaryInsertWithHeight h a l).depth ≤ h := by
  induction h generalizing l with
  | zero => simp [binaryInsertWithHeight]
  | succ h ih =>
    simp only [binaryInsertWithHeight]
    split
    · simp
    · simp only [depth_node, depth_map]
      exact Nat.succ_le_succ (max_le (ih _) (ih _))

/-- Bounded binary insertion preserves all original items and adds the new item once. -/
theorem eval_binaryInsertWithHeight_perm (h : ℕ) (a : Fin n) (l : List (Fin n))
    (x : Fin n → β) : ((binaryInsertWithHeight h a l).eval x).Perm (a :: l) := by
  induction h generalizing l with
  | zero => simp [binaryInsertWithHeight]
  | succ h ih =>
    cases he : l.drop (l.length / 2) with
    | nil => simp [binaryInsertWithHeight, he]
    | cons b r =>
      simp only [binaryInsertWithHeight, he]
      have hl : l.take (l.length / 2) ++ b :: r = l := by
        rw [← he, List.take_append_drop]
      simp only [eval_node, eval_map]
      split_ifs
      · exact ((ih r).cons b |>.append_left _).trans
          (by
            simpa [List.append_assoc, hl] using
              (List.perm_middle (a := a) (l₁ := l.take (l.length / 2) ++ [b]) (l₂ := r)))
      · exact ((ih _).append_right _).trans (by rw [List.cons_append, hl])

/-- Bounded binary insertion preserves sortedness when the budget covers all insertion gaps. -/
theorem eval_binaryInsertWithHeight_pairwise (h : ℕ) (a : Fin n) (l : List (Fin n))
    (x : Fin n → β) (hl : l.Pairwise (fun i j => x i ≤ x j))
    (hlen : l.length < 2 ^ h) :
    ((binaryInsertWithHeight h a l).eval x).Pairwise (fun i j => x i ≤ x j) := by
  induction h generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [this, binaryInsertWithHeight]
  | succ h ih =>
    cases he : l.drop (l.length / 2) with
    | nil =>
      have : l = [] := by
        have := List.length_drop (i := l.length / 2) (l := l)
        rw [he] at this
        have : l.length = 0 := by simp only [List.length_nil] at this; omega
        exact List.eq_nil_of_length_eq_zero this
      simp [this, binaryInsertWithHeight]
    | cons b r =>
      simp only [binaryInsertWithHeight, he]
      let L := l.take (l.length / 2)
      have hsplit : L ++ b :: r = l := by rw [← he, List.take_append_drop]
      rw [← hsplit] at hl
      obtain ⟨hL, hbr, hcross⟩ := List.pairwise_append.mp hl
      obtain ⟨hb, hr⟩ := List.pairwise_cons.mp hbr
      have hLlen : L.length < 2 ^ h := by
        have := List.length_take (i := l.length / 2) (l := l)
        rw [Nat.pow_succ] at hlen
        dsimp [L]
        omega
      have hrlen : r.length < 2 ^ h := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
        have ht := List.length_take (i := l.length / 2) (l := l)
        rw [Nat.pow_succ] at hlen
        dsimp [L] at this
        omega
      simp only [eval_node, eval_map]
      split_ifs with hba
      · have hs := ih r hr hrlen
        have hp := eval_binaryInsertWithHeight_perm h a r x
        simp only [List.pairwise_append, List.pairwise_cons]
        refine ⟨hL, ⟨?_, hs⟩, ?_⟩ <;>
          grind [hp.mem_iff]
      · have hs := ih L hL hLlen
        have hp := eval_binaryInsertWithHeight_perm h a L x
        refine List.pairwise_append.mpr ⟨hs, hbr, ?_⟩
        grind [hp.mem_iff]

/-- Insert item `a` into the sorted list `l` by bisection among its `l.length + 1` gaps. -/
def binaryInsert (a : Fin n) (l : List (Fin n)) : CompTree n (List (Fin n)) :=
  binaryInsertWithHeight (Nat.clog 2 (l.length + 1)) a l

/-- Inserting into an empty list needs no comparison. -/
@[simp]
theorem binaryInsert_nil (a : Fin n) : binaryInsert a [] = .leaf [a] := by
  simp [binaryInsert, binaryInsertWithHeight]

/-- Binary insertion makes at most the ceiling of the base-two logarithm of the number of gaps
comparisons, even on branches not reached by a sorted input. -/
theorem depth_binaryInsert_le (a : Fin n) (l : List (Fin n)) :
    (binaryInsert a l).depth ≤ Nat.clog 2 (l.length + 1) :=
  depth_binaryInsertWithHeight_le _ _ _

/-- Binary insertion preserves all original items and adds the new item once. -/
theorem eval_binaryInsert_perm (a : Fin n) (l : List (Fin n)) (x : Fin n → β) :
    ((binaryInsert a l).eval x).Perm (a :: l) :=
  eval_binaryInsertWithHeight_perm _ _ _ _

/-- Inserting into a list sorted by the input values produces another sorted list. -/
theorem eval_binaryInsert_pairwise (a : Fin n) (l : List (Fin n)) (x : Fin n → β)
    (hl : l.Pairwise (fun i j => x i ≤ x j)) :
    ((binaryInsert a l).eval x).Pairwise (fun i j => x i ≤ x j) := by
  exact eval_binaryInsertWithHeight_pairwise _ _ _ _ hl
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _))

/-- Sort a list of items by sorting its tail and then inserting its head by bisection. -/
def binaryInsertionSort : List (Fin n) → CompTree n (List (Fin n))
  | [] => .leaf []
  | a :: l => (binaryInsertionSort l).bind (binaryInsertWithHeight (Nat.clog 2 (l.length + 1)) a)

@[simp]
theorem binaryInsertionSort_nil : binaryInsertionSort ([] : List (Fin n)) = .leaf [] := (rfl)

/-- Sorting a nonempty list composes the tail's sorting tree with bounded binary insertion.
The insertion budget depends on the original tail's length, uniformly over all leaves. -/
@[simp]
theorem binaryInsertionSort_cons (a : Fin n) (l : List (Fin n)) :
    binaryInsertionSort (a :: l) =
      (binaryInsertionSort l).bind (binaryInsertWithHeight (Nat.clog 2 (l.length + 1)) a) := (rfl)

/-- Binary insertion sort rearranges the original list of items. -/
theorem eval_binaryInsertionSort_perm (l : List (Fin n)) (x : Fin n → β) :
    ((binaryInsertionSort l).eval x).Perm l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [binaryInsertionSort, eval_bind]
    exact (eval_binaryInsertWithHeight_perm _ a _ x).trans (ih.cons a)

/-- On a nonempty list, sorting evaluates the tail first and inserts the head into that output. -/
theorem eval_binaryInsertionSort_cons (a : Fin n) (l : List (Fin n)) (x : Fin n → β) :
    (binaryInsertionSort (a :: l)).eval x =
      (binaryInsert a ((binaryInsertionSort l).eval x)).eval x := by
  have hp := eval_binaryInsertionSort_perm l x
  simp only [binaryInsertionSort, eval_bind, binaryInsert, hp.length_eq]

/-- Sorting a nonempty list adds the tail's sorting cost and the head's insertion cost. -/
theorem cost_binaryInsertionSort_cons (a : Fin n) (l : List (Fin n)) (x : Fin n → β) :
    (binaryInsertionSort (a :: l)).cost x =
      (binaryInsertionSort l).cost x +
        (binaryInsert a ((binaryInsertionSort l).eval x)).cost x := by
  have hp := eval_binaryInsertionSort_perm l x
  simp only [binaryInsertionSort_cons, cost_bind, binaryInsert, hp.length_eq]

/-- The output of binary insertion sort is sorted by the input values, allowing ties. -/
theorem eval_binaryInsertionSort_pairwise (l : List (Fin n)) (x : Fin n → β) :
    ((binaryInsertionSort l).eval x).Pairwise (fun i j => x i ≤ x j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [eval_binaryInsertionSort_cons]
    exact eval_binaryInsert_pairwise _ _ _ ih

/-- Sorting a list by binary insertion has depth at most the sum of the logarithmic insertion
bounds for its successive lengths. -/
theorem depth_binaryInsertionSort_le (l : List (Fin n)) :
    (binaryInsertionSort l).depth ≤ ∑ i ∈ Finset.range l.length, Nat.clog 2 (i + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [binaryInsertionSort, List.length_cons, Finset.sum_range_succ]
    exact (depth_bind_le _ _ (fun _ => depth_binaryInsertWithHeight_le _ _ _)).trans
      (Nat.add_le_add_right ih _)

/-! ### From sorted lists to rankings -/

/-- If a list-valued tree outputs, on every ranking of `A`, a list of all items sorted by that
ranking, then it gives pairwise different outputs on `A`. -/
theorem injOn_eval_of_perm_of_pairwise (t : CompTree n (List (Fin n)))
    {A : Set (Equiv.Perm (Fin n))}
    (hp : ∀ σ ∈ A, (t.eval ⇑σ).Perm (List.finRange n))
    (hs : ∀ σ ∈ A, (t.eval ⇑σ).Pairwise fun i j => σ i ≤ σ j) :
    Set.InjOn (fun σ : Equiv.Perm (Fin n) => t.eval ⇑σ) A := by
  -- A ranking sends the `r`-th entry of a list of all items sorted by it to `r`.
  have key (σ) (hσ : σ ∈ A) : (t.eval ⇑σ).map σ = List.finRange n :=
    (((hp σ hσ).map σ).trans σ.map_finRange_perm).eq_of_sortedLE
      (List.pairwise_map.2 (hs σ hσ)).sortedLE (List.sortedLT_finRange n).sortedLE
  intro σ hσ τ hτ h
  have hσ' := key σ hσ
  dsimp only at h
  rw [h] at hσ'
  ext i
  have hi : i ∈ t.eval ⇑τ := (hp τ hτ).mem_iff.2 (List.mem_finRange i)
  exact congrArg Fin.val (List.map_eq_map_iff.1 (hσ'.trans (key τ hτ).symm) i hi)

/-- A list-valued tree that outputs, on every ranking of `A`, a list of all items sorted by that
ranking can be relabelled into a tree of no greater depth that outputs every ranking of `A`. -/
theorem exists_solves_depth_le_of_perm_of_pairwise (s : CompTree n (List (Fin n)))
    {A : Set (Equiv.Perm (Fin n))}
    (hp : ∀ σ ∈ A, (s.eval ⇑σ).Perm (List.finRange n))
    (hs : ∀ σ ∈ A, (s.eval ⇑σ).Pairwise fun i j => σ i ≤ σ j) :
    ∃ t : CompTree n (Equiv.Perm (Fin n)), t.Solves A (fun σ τ => τ = σ) ∧ t.depth ≤ s.depth := by
  obtain ⟨f, hf⟩ := s.exists_map_solves_of_injOn (s.injOn_eval_of_perm_of_pairwise hp hs)
  exact ⟨s.map f, hf, (depth_map f s).le⟩

/-- **Binary insertion sorting bound.** There exists a tree that returns the ranking of every
input and has depth at most `⌈log₂ 1⌉ + ⋯ + ⌈log₂ n⌉`. -/
theorem exists_sorting_tree_depth_le (n : ℕ) :
    ∃ t : CompTree n (Equiv.Perm (Fin n)),
      t.Solves Set.univ (fun σ τ => τ = σ) ∧
        t.depth ≤ ∑ i ∈ Finset.range n, Nat.clog 2 (i + 1) := by
  obtain ⟨t, ht, hdepth⟩ := exists_solves_depth_le_of_perm_of_pairwise
    (binaryInsertionSort (List.finRange n)) (A := Set.univ)
    (fun σ _ => eval_binaryInsertionSort_perm _ _) fun σ _ => eval_binaryInsertionSort_pairwise _ _
  refine ⟨t, ht, hdepth.trans ?_⟩
  simpa only [List.length_finRange] using depth_binaryInsertionSort_le (List.finRange n)

end TauCeti.CompTree
