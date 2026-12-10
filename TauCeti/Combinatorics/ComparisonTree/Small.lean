/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparisonTree.Insertion
public import TauCeti.Combinatorics.ComparisonTree.Sorting
import Mathlib.Tactic.IntervalCases

/-!
# Optimal comparison sorting on at most five items

Binary insertion attains the counting lower bound on at most four items. On five items,
merge insertion saves one comparison: order the first two and next two argument positions,
then compare their larger members, giving a sorted chain of three items and one pending
item below its top. Insert the fifth item into the chain using two comparisons, then insert
the pending item into the first three entries using at most two more. The resulting tree
has depth seven.

The list-valued construction works in every linear order, with ties allowed. Relabelling
its leaves gives a ranking-valued sorting tree, and the factorial counting lower bound
establishes the exact comparison complexity for every `n ≤ 5`.

## References

* H. B. Demuth, *Electronic Data Sorting*, PhD thesis, Stanford University (1956),
  pp. 41–43: the seven-comparison method for five items, as credited by Knuth.
* L. R. Ford and S. M. Johnson, *A tournament problem*, American Mathematical Monthly 66
  (1959), 387–389: the generalization to merge insertion.
* D. E. Knuth, *The Art of Computer Programming*, Volume 3, *Sorting and Searching*,
  second edition, Section 5.3.1: sorting by merge insertion.
-/

public section

namespace TauCeti.CompTree

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- Finish merge insertion when `x a ≤ x b ≤ x d` and `x c ≤ x d`.
Insert `e` into the chain, then insert `c` into the first three entries. The omitted last
entry has value at least `x d`, so it also has value at least `x c`. -/
private def finishFive (a b c d e : Fin n) : CompTree n (List (Fin n)) :=
  (binaryInsertWithHeight 2 e [a, b, d]).bind fun s =>
    (binaryInsertWithHeight 2 c (s.take 3)).map (· ++ s.drop 3)

private theorem depth_finishFive (a b c d e : Fin n) :
    (finishFive a b c d e).depth = 4 := by
  simp [finishFive, binaryInsertWithHeight_succ]

private theorem eval_finishFive_perm (a b c d e : Fin n) (x : Fin n → β) :
    ((finishFive a b c d e).eval x).Perm [a, b, c, d, e] := by
  rw [finishFive, eval_bind, eval_map]
  exact ((eval_binaryInsertWithHeight_perm 2 c _ x).append_right _).trans (by
    rw [List.cons_append, List.take_append_drop]
    exact ((eval_binaryInsertWithHeight_perm 2 e [a, b, d] x).cons c).trans (by
      simp [List.perm_iff_count, List.count_cons, Nat.add_comm, Nat.add_left_comm]))

private theorem eval_finishFive_pairwise (a b c d e : Fin n) (x : Fin n → β)
    (hab : x a ≤ x b) (hbd : x b ≤ x d) (hcd : x c ≤ x d) :
    ((finishFive a b c d e).eval x).Pairwise (fun i j => x i ≤ x j) := by
  simp [finishFive, binaryInsertWithHeight_succ]
  split_ifs <;> simp_all <;> grind

/-- Sort five items by merge insertion. The items need not be distinct.
Two comparisons order the first two and next two argument positions, a third compares
their larger members, and four more suffice to insert the remaining items into the resulting
three-item chain. -/
def mergeInsertionSortFive (a b c d e : Fin n) : CompTree n (List (Fin n)) :=
  .node a b
    (.node c d
      (.node b d (finishFive a b c d e) (finishFive c d a b e))
      (.node b c (finishFive a b d c e) (finishFive d c a b e)))
    (.node c d
      (.node a d (finishFive b a c d e) (finishFive c d b a e))
      (.node a c (finishFive b a d c e) (finishFive d c b a e)))

/-- Evaluate merge insertion by ordering the two pairs and inserting the remaining items.
The strict tests specify the output even when input values are tied. -/
theorem eval_mergeInsertionSortFive (a b c d e : Fin n) (x : Fin n → β) :
    (mergeInsertionSortFive a b c d e).eval x =
      let finish (a b c d : Fin n) :=
        let s := (binaryInsertWithHeight 2 e [a, b, d]).eval x
        (binaryInsertWithHeight 2 c (s.take 3)).eval x ++ s.drop 3
      if x a < x b then
        if x c < x d then
          if x b < x d then finish a b c d else finish c d a b
        else if x b < x c then finish a b d c else finish d c a b
      else
        if x c < x d then
          if x a < x d then finish b a c d else finish c d b a
        else if x a < x c then finish b a d c else finish d c b a := by
  simp only [mergeInsertionSortFive, finishFive, eval_node, eval_bind, eval_map]

/-- The cost consists of three pair-ordering comparisons followed by two bounded insertions. -/
@[simp]
theorem cost_mergeInsertionSortFive (a b c d e : Fin n) (x : Fin n → β) :
    (mergeInsertionSortFive a b c d e).cost x =
      let finish (a b c d : Fin n) :=
        let s := (binaryInsertWithHeight 2 e [a, b, d]).eval x
        (binaryInsertWithHeight 2 e [a, b, d]).cost x +
          (binaryInsertWithHeight 2 c (s.take 3)).cost x
      (if x a < x b then
        if x c < x d then
          if x b < x d then finish a b c d else finish c d a b
        else if x b < x c then finish a b d c else finish d c a b
      else
        if x c < x d then
          if x a < x d then finish b a c d else finish c d b a
        else if x a < x c then finish b a d c else finish d c b a) + 3 := by
  simp only [mergeInsertionSortFive, finishFive, cost_node, cost_bind, cost_map]
  split_ifs <;> omega

/-- The five-item merge-insertion tree has depth seven, including unreachable branches. -/
@[simp]
theorem depth_mergeInsertionSortFive (a b c d e : Fin n) :
    (mergeInsertionSortFive a b c d e).depth = 7 := by
  simp [mergeInsertionSortFive, depth_finishFive]

/-- Merge insertion preserves the five original items with their multiplicities. -/
@[simp]
theorem eval_mergeInsertionSortFive_perm (a b c d e : Fin n) (x : Fin n → β) :
    ((mergeInsertionSortFive a b c d e).eval x).Perm [a, b, c, d, e] := by
  simp only [mergeInsertionSortFive, eval_node]
  split_ifs
  all_goals
    refine (eval_finishFive_perm _ _ _ _ _ x).trans ?_
    simp [List.perm_iff_count, List.count_cons, Nat.add_comm, Nat.add_left_comm]

/-- Merge insertion orders the five items by their input values, allowing ties. -/
@[simp]
theorem eval_mergeInsertionSortFive_pairwise (a b c d e : Fin n) (x : Fin n → β) :
    ((mergeInsertionSortFive a b c d e).eval x).Pairwise (fun i j => x i ≤ x j) := by
  simp only [mergeInsertionSortFive, eval_node]
  split_ifs
  all_goals apply eval_finishFive_pairwise <;> grind

/-- Five items can be sorted by a ranking-valued comparison tree of depth at most seven. -/
theorem exists_sorting_tree_five_depth_le :
    ∃ t : CompTree 5 (Equiv.Perm (Fin 5)),
      t.Solves Set.univ (fun σ τ => τ = σ) ∧ t.depth ≤ 7 := by
  have hrange : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  obtain ⟨f, hf⟩ := exists_map_solves_of_eval_perm_of_eval_pairwise (A := Set.univ)
    (mergeInsertionSortFive (n := 5) 0 1 2 3 4)
    (fun σ _ => by simpa only [hrange] using
      eval_mergeInsertionSortFive_perm 0 1 2 3 4 ⇑σ)
    (fun σ _ => eval_mergeInsertionSortFive_pairwise 0 1 2 3 4 ⇑σ)
  exact ⟨_, hf, by simp⟩

end TauCeti.CompTree

namespace TauCeti

open CompTree

/-- **Optimal small comparison sorts.** On at most five items the comparison complexity of
sorting is exactly the ceiling of the base-two logarithm of the factorial. This includes
zero and one item, whose complexity is zero. -/
theorem isComparisonComplexity_sorting_of_le_five (n : ℕ) (hn : n ≤ 5) :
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

end TauCeti
