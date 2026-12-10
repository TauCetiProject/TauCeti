/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparisonTree.Insertion
import Mathlib.Tactic.IntervalCases

/-!
# Optimal comparison sorting on at most five items

Binary insertion attains the counting lower bound on at most four items. On five items,
merge insertion saves one comparison: compare two disjoint pairs and then their larger
members, giving a sorted chain of three items and one pending item below its top. Insert
the fifth item into the chain using two comparisons, then insert the pending item below
the old top using two more. The resulting tree has depth seven.

The list-valued construction works in every linear order, with ties allowed. Relabelling
its leaves gives a ranking-valued sorting tree, and the factorial counting lower bound
establishes the exact comparison complexity for every `n ≤ 5`.

## References

* L. R. Ford and S. M. Johnson, *A tournament problem*, American Mathematical Monthly 66
  (1959), 387–389: merge insertion.
* D. E. Knuth, *The Art of Computer Programming*, Volume 3, *Sorting and Searching*,
  second edition, Section 5.3.1: sorting by merge insertion.
-/

public section

namespace TauCeti.CompTree

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- Finish merge insertion given the chain `a ≤ b ≤ d` and the pending item `c ≤ d`.
First insert `e` into the chain, then insert `c` into the prefix below `d`. -/
private def finishFive (a b c d e : Fin n) : CompTree n (List (Fin n)) :=
  .node e b
    (.node e a
      ((binaryInsertWithHeight 2 c [e, a, b]).map (· ++ [d]))
      ((binaryInsertWithHeight 2 c [a, e, b]).map (· ++ [d])))
    (.node e d
      ((binaryInsertWithHeight 2 c [a, b, e]).map (· ++ [d]))
      ((binaryInsertWithHeight 2 c [a, b]).map (· ++ [d, e])))

private theorem depth_finishFive_le (a b c d e : Fin n) :
    (finishFive a b c d e).depth ≤ 4 := by
  have h₁ := depth_binaryInsertWithHeight_le 2 c [e, a, b]
  have h₂ := depth_binaryInsertWithHeight_le 2 c [a, e, b]
  have h₃ := depth_binaryInsertWithHeight_le 2 c [a, b, e]
  have h₄ := depth_binaryInsertWithHeight_le 2 c [a, b]
  simp only [finishFive, depth_node, depth_map]
  omega

private theorem eval_finishFive_perm (a b c d e : Fin n) (x : Fin n → β) :
    ((finishFive a b c d e).eval x).Perm [a, b, c, d, e] := by
  simp only [finishFive, eval_node, eval_map]
  split_ifs
  all_goals
    refine ((eval_binaryInsertWithHeight_perm 2 c _ x).append_right _).trans ?_
    simp [List.perm_iff_count, List.count_cons, Nat.add_comm, Nat.add_left_comm]

private theorem eval_finishFive_pairwise (a b c d e : Fin n) (x : Fin n → β)
    (hab : x a ≤ x b) (hbd : x b ≤ x d) (hcd : x c ≤ x d) :
    ((finishFive a b c d e).eval x).Pairwise (fun i j => x i ≤ x j) := by
  simp only [finishFive, eval_node, eval_map]
  split_ifs with heb hea hed
  all_goals
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact eval_binaryInsertWithHeight_pairwise 2 c _ x
        (by simp only [List.pairwise_cons]; grind)
        (by simp)
    · simp only [List.pairwise_cons]
      grind
    · intro i hi j hj
      rw [(eval_binaryInsertWithHeight_perm 2 c _ x).mem_iff] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      grind

/-- Sort five items by merge insertion. The items need not be distinct.
Two comparisons order disjoint pairs, a third compares their larger members, and four
more suffice to insert the remaining items into the resulting three-item chain. -/
def mergeInsertionSortFive (a b c d e : Fin n) : CompTree n (List (Fin n)) :=
  .node a b
    (.node c d
      (.node b d (finishFive a b c d e) (finishFive c d a b e))
      (.node b c (finishFive a b d c e) (finishFive d c a b e)))
    (.node c d
      (.node a d (finishFive b a c d e) (finishFive c d b a e))
      (.node a c (finishFive b a d c e) (finishFive d c b a e)))

/-- Merge insertion sorts five items with at most seven comparisons on every branch. -/
theorem depth_mergeInsertionSortFive_le (a b c d e : Fin n) :
    (mergeInsertionSortFive a b c d e).depth ≤ 7 := by
  simp only [mergeInsertionSortFive, depth_node]
  have h := fun a b c d => depth_finishFive_le a b c d e
  grind

/-- Merge insertion preserves the five original items with their multiplicities. -/
theorem eval_mergeInsertionSortFive_perm (a b c d e : Fin n) (x : Fin n → β) :
    ((mergeInsertionSortFive a b c d e).eval x).Perm [a, b, c, d, e] := by
  simp only [mergeInsertionSortFive, eval_node]
  split_ifs
  all_goals
    refine (eval_finishFive_perm _ _ _ _ _ x).trans ?_
    simp [List.perm_iff_count, List.count_cons, Nat.add_comm, Nat.add_left_comm]

/-- Merge insertion orders the five items by their input values, allowing ties. -/
theorem eval_mergeInsertionSortFive_pairwise (a b c d e : Fin n) (x : Fin n → β) :
    ((mergeInsertionSortFive a b c d e).eval x).Pairwise (fun i j => x i ≤ x j) := by
  simp only [mergeInsertionSortFive, eval_node]
  split_ifs
  all_goals apply eval_finishFive_pairwise <;> grind

/-- Five items can be sorted by a ranking-valued comparison tree of depth at most seven. -/
theorem exists_sorting_tree_five_depth_le :
    ∃ t : CompTree 5 (Equiv.Perm (Fin 5)),
      t.Solves Set.univ (fun σ τ => τ = σ) ∧ t.depth ≤ 7 := by
  obtain ⟨t, ht, hd⟩ := exists_sorting_tree_of_list (mergeInsertionSortFive (n := 5) 0 1 2 3 4)
    (fun σ => by simpa [List.finRange_succ] using
      eval_mergeInsertionSortFive_perm 0 1 2 3 4 ⇑σ)
    (fun σ => eval_mergeInsertionSortFive_pairwise 0 1 2 3 4 ⇑σ)
  exact ⟨t, ht, hd.le.trans (depth_mergeInsertionSortFive_le _ _ _ _ _)⟩

/-- **Optimal small comparison sorts.** On at most five items the comparison complexity of
sorting is exactly the ceiling of the base-two logarithm of the factorial. This includes
zero and one item, whose complexity is zero. -/
theorem isComparisonComplexity_sorting_le_five (n : ℕ) (hn : n ≤ 5) :
    IsComparisonComplexity (Set.univ : Set (Equiv.Perm (Fin n)))
      (fun σ τ => τ = σ) (Nat.clog 2 n.factorial) := by
  refine ⟨?_, fun t ht => ?_⟩
  · by_cases h : n = 5
    · subst n
      have hlog : Nat.clog 2 (Nat.factorial 5) = 7 := by decide
      rw [hlog]
      exact exists_sorting_tree_five_depth_le
    · obtain ⟨t, ht, hd⟩ := exists_sorting_tree_depth_le n
      refine ⟨t, ht, hd.trans ?_⟩
      have hn' : n ≤ 4 := by omega
      interval_cases n <;> decide
  · obtain ⟨σ, hσ⟩ := exists_clog_factorial_le_cost t ht
    exact ⟨σ, Set.mem_univ _, hσ⟩

end TauCeti.CompTree
