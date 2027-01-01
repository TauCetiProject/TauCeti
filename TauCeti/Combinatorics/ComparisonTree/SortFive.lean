/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparisonTree.Complexity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Combinatorics.ComparisonTree.Insertion
import TauCeti.Combinatorics.ComparisonTree.Sorting
import Mathlib.Tactic.IntervalCases

/-!
# Exact sorting complexity for at most five items

`TauCeti.isComparisonComplexity_sort_of_le_five` attains the counting bound
`⌈log₂ n!⌉` for `n ≤ 5`. Binary insertion suffices through four items but uses an
eighth comparison for five. The Ford–Johnson strategy `TauCeti.CompTree.mergeInsertionFive`
sorts five items in seven comparisons, even allowing ties in the input values.

Order two pairs and compare their larger items. This gives a chain of three and a fourth
item bounded above by the top of the chain. Insert the fifth item into the chain. Its new
maximum still bounds the fourth item, so the final insertion can set that maximum aside.
Both insertions therefore have just four gaps to search.

## References

* L. R. Ford, Jr. and S. M. Johnson, *A tournament problem*, American Mathematical Monthly
  66 (1959), 387–389.
-/

namespace TauCeti
namespace CompTree

variable {n : ℕ} {β : Type*} [LinearOrder β]

private def orderPair (a b : Fin n) : CompTree n (Fin n × Fin n) :=
  node a b (leaf (a, b)) (leaf (b, a))

private theorem eval_orderPair (a b : Fin n) (x : Fin n → β) :
    let p := (orderPair a b).eval x
    x p.1 ≤ x p.2 ∧ [p.1, p.2].Perm [a, b] := by
  simp only [orderPair, eval_node, eval_leaf]
  split_ifs with h
  · exact ⟨h.le, .refl _⟩
  · exact ⟨le_of_not_gt h, .swap _ _ _⟩

-- Here a ≤ b ≤ d and c ≤ d. The last item after inserting e is at least d.
private def finishFive (a b c d e : Fin n) : CompTree n (List (Fin n)) :=
  (binaryInsertWithHeight 2 e [a, b, d]).bind fun l =>
    (binaryInsertWithHeight 2 c l.dropLast).map (· ++ l.getLast?.toList)

private theorem eval_finishFive (a b c d e : Fin n) (x : Fin n → β)
    (hab : x a ≤ x b) (hbd : x b ≤ x d) (hcd : x c ≤ x d) :
    ((finishFive a b c d e).eval x).Perm [a, b, c, d, e] ∧
      ((finishFive a b c d e).eval x).Pairwise (fun i j => x i ≤ x j) := by
  let l := (binaryInsertWithHeight 2 e [a, b, d]).eval x
  have hp : l.Perm [e, a, b, d] := eval_binaryInsertWithHeight_perm ..
  have hs : l.Pairwise (fun i j => x i ≤ x j) :=
    eval_binaryInsertWithHeight_pairwise 2 e [a, b, d] x
      (by simp [hab, hbd, hab.trans hbd]) (by simp)
  have hd : d ∈ l := hp.mem_iff.mpr (by simp)
  have hne := List.ne_nil_of_mem hd
  have hmax (i) (hi : i ∈ l) : x i ≤ x (l.getLast hne) :=
    hs.rel_getLast_of_rel_getLast_getLast hi le_rfl
  have hq := eval_binaryInsertWithHeight_perm 2 c l.dropLast x
  rw [finishFive, eval_bind, eval_map, List.getLast?_eq_some_getLast hne]
  constructor
  · have h := hq.append_right [l.getLast hne]
    rw [List.cons_append, List.dropLast_append_getLast] at h
    exact h.trans ((hp.cons c).trans ((List.perm_append_comm_assoc [c] [e, a, b] [d]).trans
      (List.perm_append_singleton e [a, b, c, d]).symm))
  · refine List.pairwise_append.mpr ⟨eval_binaryInsertWithHeight_pairwise 2 c l.dropLast x
      (hs.sublist (List.dropLast_sublist l)) ?_, by simp, ?_⟩
    · rw [List.length_dropLast, hp.length_eq]
      simp
    · intro i hi j hj
      obtain rfl := List.mem_singleton.mp hj
      rcases List.mem_cons.mp (hq.mem_iff.mp hi) with rfl | hi
      · exact hcd.trans (hmax d hd)
      · exact hmax i (List.dropLast_subset _ hi)

/-- The five-item Ford–Johnson comparison tree. It returns a list of the supplied indices
ordered by their values. -/
public def mergeInsertionFive (a b c d e : Fin n) : CompTree n (List (Fin n)) :=
  (orderPair a b).bind fun p =>
    (orderPair c d).bind fun q =>
      node p.2 q.2 (finishFive p.1 p.2 q.1 q.2 e) (finishFive q.1 q.2 p.1 p.2 e)

/-- Each of the two binary insertions uses at most two comparisons after the initial
three comparisons. -/
public theorem depth_mergeInsertionFive_le (a b c d e : Fin n) :
    (mergeInsertionFive a b c d e).depth ≤ 7 := by
  have h (i j k m : Fin n) : (finishFive i j k m e).depth ≤ 4 := by
    refine (depth_bind_le _ _ (d := 2) (fun l => ?_)).trans
      (Nat.add_le_add_right (depth_binaryInsertWithHeight_le 2 e [i, j, m]) _)
    rw [depth_map]
    exact depth_binaryInsertWithHeight_le ..
  simp only [mergeInsertionFive, orderPair, bind_node, bind_leaf, depth_node]
  repeat' first | apply Nat.succ_le_succ | apply max_le | exact h ..

/-- Merge insertion returns a permutation of the five indices sorted by the input values.
Neither the indices nor their values need to be distinct. -/
public theorem eval_mergeInsertionFive (a b c d e : Fin n) (x : Fin n → β) :
    ((mergeInsertionFive a b c d e).eval x).Perm [a, b, c, d, e] ∧
      ((mergeInsertionFive a b c d e).eval x).Pairwise (fun i j => x i ≤ x j) := by
  let p := (orderPair a b).eval x
  let q := (orderPair c d).eval x
  obtain ⟨hp, h₁⟩ := eval_orderPair a b x
  obtain ⟨hq, h₂⟩ := eval_orderPair c d x
  have hperm : [p.1, p.2, q.1, q.2, e].Perm [a, b, c, d, e] :=
    h₁.append (h₂.append_right [e])
  rw [mergeInsertionFive, eval_bind, eval_bind, eval_node]
  split_ifs with h
  · obtain ⟨ht, hs⟩ := eval_finishFive _ _ _ _ e x hp h.le hq
    exact ⟨ht.trans hperm, hs⟩
  · obtain ⟨ht, hs⟩ := eval_finishFive _ _ _ _ e x hq (le_of_not_gt h) hp
    exact ⟨ht.trans ((List.perm_append_comm_assoc [q.1, q.2] [p.1, p.2] [e]).trans hperm), hs⟩

end CompTree

/-- For at most five items the worst-case comparison complexity of sorting is exactly
`⌈log₂ n!⌉`, giving respectively `0, 0, 1, 3, 5, 7` comparisons. -/
public theorem isComparisonComplexity_sort_of_le_five {n : ℕ} (hn : n ≤ 5) :
    IsComparisonComplexity (Set.univ : Set (Equiv.Perm (Fin n)))
      (fun σ τ => τ = σ) (Nat.clog 2 n.factorial) where
  exists_solves_depth_le := by
    rcases hn.eq_or_lt with rfl | h
    · have hr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
      obtain ⟨t, ht, hd⟩ := CompTree.exists_solves_depth_le_of_perm_of_pairwise
        (CompTree.mergeInsertionFive 0 1 2 3 4) (A := Set.univ)
        (fun σ _ => hr.symm ▸ (CompTree.eval_mergeInsertionFive 0 1 2 3 4 ⇑σ).1)
        (fun σ _ => (CompTree.eval_mergeInsertionFive 0 1 2 3 4 ⇑σ).2)
      exact ⟨t, ht, hd.trans ((CompTree.depth_mergeInsertionFive_le ..).trans (by decide))⟩
    · obtain ⟨t, ht, hd⟩ := CompTree.exists_sorting_tree_depth_le n
      exact ⟨t, ht, hd.trans (by interval_cases n <;> decide)⟩
  exists_le_cost t ht := by
    obtain ⟨σ, hσ⟩ := t.exists_clog_factorial_le_cost ht
    exact ⟨σ, Set.mem_univ _, hσ⟩

end TauCeti
