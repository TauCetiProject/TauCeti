/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Basic
public import TauCeti.Combinatorics.DecisionTree.Basic

/-!
# Removing repeated queries from decision trees

A decision tree can query the same variable twice on a path. In particular, a path of
maximum length might require inconsistent answers and be followed by no input.
`TauCeti.DecisionTree.prune` skips queries whose answers are already known, either from
a partial assignment or from earlier queries on the same path. With no initial assignment
this preserves both the output and the set of variables queried at each input.

In a read-once tree some input sees as many distinct variables as the depth of the tree.
Consequently `TauCeti.decisionTreeDepth_le_iff_card_queriedVars_le` allows one to charge just
once for each distinct variable queried on an actual input. The theorem
`TauCeti.DecisionTree.exists_isReadOnceOn_depth_eq_decisionTreeDepth` gives a tree attaining the
least depth with no repeated query on any path.

The decision-tree model is that of Harry Buhrman and Ronald de Wolf, *Complexity measures and
decision tree complexity: a survey*, Theoretical Computer Science 288 (2002), §3.1.
-/

public section

open Finset Function

namespace TauCeti

variable {n : ℕ}

namespace DecisionTree

/-- A tree is read-once on `S` if every root-to-leaf path queries only variables in `S`,
each at most once. The two subtrees may use the same variables as one another. -/
def IsReadOnceOn : DecisionTree n → Finset (Fin n) → Prop
  | leaf _, _ => True
  | node i t₀ t₁, S => i ∈ S ∧ t₀.IsReadOnceOn (S.erase i) ∧ t₁.IsReadOnceOn (S.erase i)

variable {T : DecisionTree n} {S R : Finset (Fin n)}

/-- A leaf is read-once for every set of allowed variables. -/
@[simp]
theorem isReadOnceOn_leaf (b : Bool) (S : Finset (Fin n)) : (leaf b).IsReadOnceOn S := by
  simp [IsReadOnceOn]

/-- After the root query, neither subtree may query the root variable again. -/
@[simp]
theorem isReadOnceOn_node (i : Fin n) (t₀ t₁ : DecisionTree n) (S : Finset (Fin n)) :
    (node i t₀ t₁).IsReadOnceOn S ↔
      i ∈ S ∧ t₀.IsReadOnceOn (S.erase i) ∧ t₁.IsReadOnceOn (S.erase i) := by
  rw [IsReadOnceOn]

/-- Enlarging the set of allowed variables preserves the read-once property. -/
theorem IsReadOnceOn.mono (h : T.IsReadOnceOn S) (hSR : S ⊆ R) : T.IsReadOnceOn R := by
  induction T generalizing S R with
  | leaf => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi, h₀, h₁⟩ := (isReadOnceOn_node ..).mp h
    exact (isReadOnceOn_node ..).mpr
      ⟨hSR hi, ih₀ h₀ (erase_subset_erase i hSR), ih₁ h₁ (erase_subset_erase i hSR)⟩

/-- Every query along the path of an input belongs to the allowed set. -/
theorem IsReadOnceOn.queriedVars_subset (h : T.IsReadOnceOn S) (x : Fin n → Bool) :
    T.queriedVars x ⊆ S := by
  induction T generalizing S with
  | leaf => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi, h₀, h₁⟩ := (isReadOnceOn_node ..).mp h
    rw [queriedVars_node]
    refine insert_subset hi (Subset.trans ?_ (erase_subset i S))
    split
    · exact ih₁ h₁
    · exact ih₀ h₀

/-- Remove queries with a known answer, starting with the answers `a` on `S`.
After each fresh query its answer becomes known throughout the corresponding subtree. -/
def prune : DecisionTree n → Finset (Fin n) → (Fin n → Bool) → DecisionTree n
  | leaf b, _, _ => leaf b
  | node i t₀ t₁, S, a =>
    if i ∈ S then
      if a i then t₁.prune S a else t₀.prune S a
    else
      node i (t₀.prune (insert i S) (update a i false))
        (t₁.prune (insert i S) (update a i true))

/-- Pruning leaves the label of a leaf unchanged. -/
@[simp]
theorem prune_leaf (b : Bool) (S : Finset (Fin n)) (a : Fin n → Bool) :
    (leaf b).prune S a = leaf b := by
  rw [prune]

/-- A known query disappears, leaving just the subtree selected by its answer. -/
@[simp]
theorem prune_node_of_mem {i : Fin n} (hi : i ∈ S) (t₀ t₁ : DecisionTree n) (a : Fin n → Bool) :
    (node i t₀ t₁).prune S a = if a i then t₁.prune S a else t₀.prune S a := by
  rw [prune, ite_eq_left hi]

/-- A fresh query survives and fixes one more variable in each subtree. -/
@[simp]
theorem prune_node_of_notMem {i : Fin n} (hi : i ∉ S) (t₀ t₁ : DecisionTree n)
    (a : Fin n → Bool) :
    (node i t₀ t₁).prune S a =
      node i (t₀.prune (insert i S) (update a i false))
        (t₁.prune (insert i S) (update a i true)) := by
  rw [prune, ite_eq_right hi]

/-- Pruning gives a read-once tree using only the initially unfixed variables. -/
@[simp]
theorem isReadOnceOn_prune (T : DecisionTree n) (S : Finset (Fin n)) (a : Fin n → Bool) :
    (T.prune S a).IsReadOnceOn Sᶜ := by
  induction T generalizing S a with
  | leaf => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hi : i ∈ S
    · rw [prune_node_of_mem hi]
      split
      · exact ih₁ _ _
      · exact ih₀ _ _
    · rw [prune_node_of_notMem hi, isReadOnceOn_node, ← compl_insert]
      exact ⟨mem_compl.mpr hi, ih₀ _ _, ih₁ _ _⟩

/-- The fixed points of pruning are precisely the read-once trees that avoid `S`. -/
@[simp]
theorem prune_eq_self_iff (T : DecisionTree n) (S : Finset (Fin n)) (a : Fin n → Bool) :
    T.prune S a = T ↔ T.IsReadOnceOn Sᶜ := by
  refine ⟨fun h => h ▸ T.isReadOnceOn_prune S a, ?_⟩
  induction T generalizing S a with
  | leaf => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [isReadOnceOn_node, mem_compl]
    rintro ⟨hi, h₀, h₁⟩
    rw [prune_node_of_notMem hi, ih₀ _ _ (by simpa using h₀), ih₁ _ _ (by simpa using h₁)]

private theorem prune_spec (T : DecisionTree n) (S : Finset (Fin n)) (a x : Fin n → Bool) :
    (T.prune S a).eval x = T.eval (S.piecewise a x) ∧
      (T.prune S a).queriedVars x = T.queriedVars (S.piecewise a x) \ S := by
  induction T generalizing S a with
  | leaf => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [eval_node, queriedVars_node]
    by_cases hi : i ∈ S
    · rw [prune_node_of_mem hi, piecewise_eq_of_mem _ _ _ hi, insert_sdiff_of_mem _ hi]
      cases ha : a i
      · exact ih₀ S a
      · exact ih₁ S a
    · -- The answer recorded in the chosen subtree agrees with the input.
      have h : (insert i S).piecewise (update a i (x i)) x = S.piecewise a x := by
        ext j
        by_cases hji : j = i <;> simp [Finset.piecewise, hji, hi]
      rw [prune_node_of_notMem hi, piecewise_eq_of_notMem _ _ _ hi, insert_sdiff_of_notMem _ hi]
      cases hx : x i <;> rw [hx] at h
      · simp [hx, ih₀, h, sdiff_insert]
      · simp [hx, ih₁, h, sdiff_insert]

/-- The pruned tree computes the restriction to the answers already known. -/
@[simp]
theorem eval_prune (T : DecisionTree n) (S : Finset (Fin n)) (a x : Fin n → Bool) :
    (T.prune S a).eval x = T.eval (S.piecewise a x) :=
  (prune_spec T S a x).1

/-- The pruned path queries exactly the distinct variables of the original path outside `S`. -/
@[simp]
theorem queriedVars_prune (T : DecisionTree n) (S : Finset (Fin n)) (a x : Fin n → Bool) :
    (T.prune S a).queriedVars x = T.queriedVars (S.piecewise a x) \ S :=
  (prune_spec T S a x).2

/-- Changing a variable missed by the path does not change the set of queries. -/
@[simp]
theorem queriedVars_update_of_notMem {x : Fin n → Bool} {i : Fin n}
    (hi : i ∉ T.queriedVars x) (b : Bool) :
    T.queriedVars (update x i b) = T.queriedVars x := by
  induction T with
  | leaf => simp
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [queriedVars_node, mem_insert, not_or] at hi ⊢
    rw [update_of_ne (Ne.symm hi.1)]
    cases hx : x j <;> simp_all

/-- In a read-once tree some input reaches a deepest leaf and sees that many distinct queries. -/
theorem IsReadOnceOn.exists_card_queriedVars_eq_depth (h : T.IsReadOnceOn S) :
    ∃ x, #(T.queriedVars x) = T.depth := by
  induction T generalizing S with
  | leaf => exact ⟨fun _ => false, by simp⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨-, h₀, h₁⟩ := (isReadOnceOn_node ..).mp h
    -- Force the first answer to select a deeper subtree. Its path cannot depend on that bit.
    rcases le_total t₀.depth t₁.depth with hle | hle
    · obtain ⟨x, hx⟩ := ih₁ h₁
      have hi := (subset_erase.mp (h₁.queriedVars_subset x)).2
      exact ⟨update x i true, by simp [max_eq_right hle, queriedVars_update_of_notMem hi,
        card_insert_of_notMem hi, hx]⟩
    · obtain ⟨x, hx⟩ := ih₀ h₀
      have hi := (subset_erase.mp (h₀.queriedVars_subset x)).2
      exact ⟨update x i false, by simp [max_eq_left hle, queriedVars_update_of_notMem hi,
        card_insert_of_notMem hi, hx]⟩

/-- Removing known queries cannot increase structural depth, even on unreachable paths. -/
theorem depth_prune_le (T : DecisionTree n) (S : Finset (Fin n)) (a : Fin n → Bool) :
    (T.prune S a).depth ≤ T.depth := by
  obtain ⟨x, hx⟩ := (T.isReadOnceOn_prune S a).exists_card_queriedVars_eq_depth
  rw [← hx, queriedVars_prune]
  exact (card_le_card sdiff_subset).trans (T.card_queriedVars_le_depth _)

/-- Every Boolean function admits an optimal tree with no repeated query on any path. -/
theorem exists_isReadOnceOn_depth_eq_decisionTreeDepth (f : (Fin n → Bool) → Bool) :
    ∃ T : DecisionTree n, T.IsReadOnceOn univ ∧ T.eval = f ∧ T.depth = decisionTreeDepth f := by
  obtain ⟨T, hT, hd⟩ := exists_eval_eq_and_depth_eq_decisionTreeDepth f
  let a : Fin n → Bool := fun _ => false
  have he : (T.prune ∅ a).eval = f := by ext x; simp [hT]
  refine ⟨T.prune ∅ a, by simpa using T.isReadOnceOn_prune ∅ a, he, le_antisymm
    ((T.depth_prune_le ∅ a).trans_eq hd) ?_⟩
  exact decisionTreeDepth_le_iff.mpr ⟨_, he, le_rfl⟩

end DecisionTree

/-- Counting only distinct variables on paths followed by actual inputs gives the same
decision-tree complexity as counting all query nodes on arbitrary paths. -/
theorem decisionTreeDepth_le_iff_card_queriedVars_le {f : (Fin n → Bool) → Bool} {d : ℕ} :
    decisionTreeDepth f ≤ d ↔
      ∃ T : DecisionTree n, T.eval = f ∧ ∀ x, #(T.queriedVars x) ≤ d := by
  rw [decisionTreeDepth_le_iff]
  constructor
  · rintro ⟨T, hT, hd⟩
    exact ⟨T, hT, fun x => (T.card_queriedVars_le_depth x).trans hd⟩
  · rintro ⟨T, hT, hd⟩
    let a : Fin n → Bool := fun _ => false
    obtain ⟨x, hx⟩ := (T.isReadOnceOn_prune ∅ a).exists_card_queriedVars_eq_depth
    refine ⟨T.prune ∅ a, by ext y; simp [hT], ?_⟩
    rw [← hx]
    simpa using hd x

end TauCeti
