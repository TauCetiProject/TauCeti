/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Piecewise
import Mathlib.Order.Lattice.Nat

/-!
# Decision trees and decision-tree complexity

A decision tree on `n` Boolean variables is a binary tree whose inner nodes each query one
variable and whose leaves carry an output in `Bool`. It computes a Boolean function
`f : (Fin n → Bool) → Bool` when the leaf that each input reaches carries the value of `f` at that
input. The decision-tree complexity `D(f)` is the least depth of a tree that computes `f`, that
is, the number of queries that suffice to find the value of `f` at the worst input.

Every Boolean function is computed by the tree that queries all variables in order and carries
the values of `f` at its leaves, so `D(f) ≤ n`. A tree of depth `0` is a leaf, so `D(f) = 0`
exactly when `f` is constant. A variable may be queried twice on a path.

## Main definitions

* `TauCeti.DecisionTree n`: decision trees on `n` Boolean variables.
* `TauCeti.DecisionTree.eval`: the output of a tree on an input.
* `TauCeti.DecisionTree.depth`: the largest number of queries on a path from the root to a leaf.
* `TauCeti.DecisionTree.queriedVars T x`: the variables queried on the path that `x` follows.
* `TauCeti.DecisionTree.queryList l x₀ k`: the tree that queries the variables of the list `l`
  and then continues with a tree `k y` chosen from the answers.
* `TauCeti.decisionTreeDepth f`: the least depth `D(f)` of a tree that computes `f`.

## Main results

* `TauCeti.DecisionTree.card_queriedVars_le_depth`,
  `TauCeti.DecisionTree.eval_eq_of_forall_mem_queriedVars`: at most `depth` variables are queried
  on the path of an input, and every input that agrees with it on them has the same output.
* `TauCeti.DecisionTree.eval_queryList`, `TauCeti.DecisionTree.depth_queryList_le`: the output
  and the depth of `queryList l x₀ k`.
* `TauCeti.DecisionTree.exists_eval_eq_and_depth_eq`: every Boolean function on `n` variables is
  computed by a tree of depth `n`.
* `TauCeti.decisionTreeDepth_le_iff`: `D(f) ≤ d` exactly when a tree of depth at most `d`
  computes `f`.
* `TauCeti.DecisionTree.exists_eval_eq_and_depth_eq_decisionTreeDepth`: some tree of depth
  `D(f)` computes `f`.
* `TauCeti.decisionTreeDepth_le_card_add`: querying a set `S` of variables first, `D(f)` is at
  most `#S` plus the largest decision-tree complexity of a function obtained from `f` by fixing
  the variables of `S`.
* `TauCeti.decisionTreeDepth_le`: `D(f) ≤ n`.
* `TauCeti.decisionTreeDepth_eq_zero_iff`: `D(f) = 0` exactly when `f` is constant.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, §3.1.
-/

public section

namespace TauCeti

/-- A decision tree on `n` Boolean variables. A leaf `leaf b` outputs `b`. A node `node i t₀ t₁`
queries the variable `i` and continues in `t₀` when it is `false` and in `t₁` when it is
`true`. -/
inductive DecisionTree (n : ℕ) : Type
  /-- The leaf with output `b`. -/
  | leaf (b : Bool)
  /-- The node that queries the variable `i`, continuing in `t₀` when it is `false` and in `t₁`
  when it is `true`. -/
  | node (i : Fin n) (t₀ t₁ : DecisionTree n)

namespace DecisionTree

variable {n : ℕ}

/-- The output of a decision tree on the input `x : Fin n → Bool`: the label of the leaf reached
by following, at every node `node i t₀ t₁`, the subtree `t₁` when `x i` is `true` and the subtree
`t₀` otherwise. -/
def eval : DecisionTree n → (Fin n → Bool) → Bool
  | leaf b, _ => b
  | node i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- The depth of a decision tree: the largest number of query nodes on a path from the root to a
leaf, including paths that no input follows. -/
def depth : DecisionTree n → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- The output of a leaf is its label. -/
@[simp]
theorem eval_leaf (b : Bool) (x : Fin n → Bool) : (leaf b : DecisionTree n).eval x = b := by
  rw [eval]

/-- A node follows its second subtree when the queried variable is `true` and its first
subtree otherwise. -/
@[simp]
theorem eval_node (i : Fin n) (t₀ t₁ : DecisionTree n) (x : Fin n → Bool) :
    (node i t₀ t₁).eval x = if x i then t₁.eval x else t₀.eval x := by
  rw [eval]

/-- A leaf has depth `0`. -/
@[simp]
theorem depth_leaf (b : Bool) : (leaf b : DecisionTree n).depth = 0 := by
  rw [depth]

/-- The depth of a node is one more than the larger depth of its two subtrees. -/
@[simp]
theorem depth_node (i : Fin n) (t₀ t₁ : DecisionTree n) :
    (node i t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by
  rw [depth]

/-- A decision tree has depth `0` exactly when it is a leaf. -/
theorem depth_eq_zero_iff {T : DecisionTree n} : T.depth = 0 ↔ ∃ b, T = leaf b := by
  cases T <;> simp

/-- The set of variables that a decision tree queries on the path that the input `x` follows from
the root to a leaf. -/
def queriedVars : DecisionTree n → (Fin n → Bool) → Finset (Fin n)
  | leaf _, _ => ∅
  | node i t₀ t₁, x => insert i (if x i then t₁.queriedVars x else t₀.queriedVars x)

/-- A leaf queries no variable. -/
@[simp]
theorem queriedVars_leaf (b : Bool) (x : Fin n → Bool) :
    (leaf b : DecisionTree n).queriedVars x = ∅ := by
  rw [queriedVars]

/-- A node queries its variable and then the variables queried on the path in the subtree that
the input follows. -/
@[simp]
theorem queriedVars_node (i : Fin n) (t₀ t₁ : DecisionTree n) (x : Fin n → Bool) :
    (node i t₀ t₁).queriedVars x =
      insert i (if x i then t₁.queriedVars x else t₀.queriedVars x) := by
  rw [queriedVars]

/-- A decision tree queries at most as many variables on the path of an input as its depth. -/
theorem card_queriedVars_le_depth (T : DecisionTree n) (x : Fin n → Bool) :
    (T.queriedVars x).card ≤ T.depth := by
  induction T with
  | leaf b => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [queriedVars_node, depth_node]
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    split
    · exact ih₁.trans (le_max_right _ _)
    · exact ih₀.trans (le_max_left _ _)

/-- If the input `y` agrees with `x` on the variables queried on the path of `x`, then the tree
has the same output on `y` as on `x`. -/
theorem eval_eq_of_forall_mem_queriedVars (T : DecisionTree n) {x y : Fin n → Bool}
    (h : ∀ i ∈ T.queriedVars x, y i = x i) : T.eval y = T.eval x := by
  induction T with
  | leaf b => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [queriedVars_node, Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨hi, h⟩ := h
    cases hx : x i
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      simpa [hi, hx] using ih₀ h
    · simp only [hx, ↓reduceIte] at h
      simpa [hi, hx] using ih₁ h

/-- If `y` agrees with `x` on the variables queried on the path of `x`, then the tree queries
the same set of variables on both inputs. -/
theorem queriedVars_eq_of_forall_mem_queriedVars (T : DecisionTree n) {x y : Fin n → Bool}
    (h : ∀ i ∈ T.queriedVars x, y i = x i) : T.queriedVars y = T.queriedVars x := by
  induction T with
  | leaf => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [queriedVars_node, Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨hi, h⟩ := h
    rw [queriedVars_node, queriedVars_node, hi]
    apply congrArg (insert i)
    cases hx : x i <;> rw [hx] at h
    · exact ih₀ h
    · exact ih₁ h

/-- Changing a variable missed by the path does not change the set of queries. -/
@[simp]
theorem queriedVars_update_of_notMem {T : DecisionTree n} {x : Fin n → Bool} {i : Fin n}
    (hi : i ∉ T.queriedVars x) (b : Bool) :
    T.queriedVars (Function.update x i b) = T.queriedVars x :=
  T.queriedVars_eq_of_forall_mem_queriedVars fun _ hj =>
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) b x

/-- The tree that queries the variables of `l` in order, starting from the input `x₀`, and then
continues with the tree `k y`, where `y` is `x₀` updated by the answers on the path. -/
def queryList : List (Fin n) → (Fin n → Bool) → ((Fin n → Bool) → DecisionTree n) →
    DecisionTree n
  | [], x₀, k => k x₀
  | i :: l, x₀, k =>
    node i (queryList l (Function.update x₀ i false) k)
      (queryList l (Function.update x₀ i true) k)

/-- With no variables left to query, `queryList` is the continuation at the current input. -/
@[simp]
theorem queryList_nil (x₀ : Fin n → Bool) (k : (Fin n → Bool) → DecisionTree n) :
    queryList [] x₀ k = k x₀ := by
  rw [queryList]

/-- `queryList (i :: l) x₀ k` queries `i`, records the answer in `x₀`, and continues with the
queries of `l`. -/
@[simp]
theorem queryList_cons (i : Fin n) (l : List (Fin n)) (x₀ : Fin n → Bool)
    (k : (Fin n → Bool) → DecisionTree n) :
    queryList (i :: l) x₀ k =
      node i (queryList l (Function.update x₀ i false) k)
        (queryList l (Function.update x₀ i true) k) := by
  rw [queryList]

/-- On the input `x`, the tree `queryList l x₀ k` gives the output of `k y` at `x`, where `y`
agrees with `x` on `l` and with `x₀` elsewhere. -/
@[simp]
theorem eval_queryList (l : List (Fin n)) (x₀ : Fin n → Bool)
    (k : (Fin n → Bool) → DecisionTree n) (x : Fin n → Bool) :
    (queryList l x₀ k).eval x = (k (l.toFinset.piecewise x x₀)).eval x := by
  induction l generalizing x₀ with
  | nil => rw [queryList_nil, List.toFinset_nil, Finset.piecewise_empty]
  | cons i l ih =>
    rw [List.toFinset_cons, Finset.piecewise_insert, Finset.update_piecewise,
      Function.update_eq_self, ← ih]
    cases hx : x i <;> simp [hx]

/-- If every continuation `k y` has depth at most `d`, then `queryList l x₀ k` has depth at most
the length of `l` plus `d`. -/
theorem depth_queryList_le (l : List (Fin n)) (x₀ : Fin n → Bool)
    {k : (Fin n → Bool) → DecisionTree n} {d : ℕ} (hk : ∀ y, (k y).depth ≤ d) :
    (queryList l x₀ k).depth ≤ l.length + d := by
  induction l generalizing x₀ with
  | nil => simpa using hk x₀
  | cons i l ih =>
    rw [queryList_cons, depth_node, List.length_cons, Nat.add_right_comm]
    exact Nat.add_le_add_right (max_le (ih _) (ih _)) 1

/-- If every continuation `k y` has depth `d`, then `queryList l x₀ k` has depth the length of
`l` plus `d`. -/
theorem depth_queryList (l : List (Fin n)) (x₀ : Fin n → Bool)
    {k : (Fin n → Bool) → DecisionTree n} {d : ℕ} (hk : ∀ y, (k y).depth = d) :
    (queryList l x₀ k).depth = l.length + d := by
  induction l generalizing x₀ with
  | nil => simpa using hk x₀
  | cons i l ih =>
    rw [queryList_cons, depth_node, ih, ih, max_self, List.length_cons, Nat.add_right_comm]

/-- Every Boolean function on `n` variables is computed by a decision tree of depth `n`: the tree
that queries all variables in order. -/
theorem exists_eval_eq_and_depth_eq (f : (Fin n → Bool) → Bool) :
    ∃ T : DecisionTree n, T.eval = f ∧ T.depth = n := by
  refine ⟨queryList (List.finRange n) (fun _ => false) fun y => leaf (f y), ?_, ?_⟩
  · ext x
    rw [eval_queryList, eval_leaf]
    congr 1
    ext j
    exact Finset.piecewise_eq_of_mem _ _ _ (List.mem_toFinset.2 (List.mem_finRange j))
  · simpa using depth_queryList (List.finRange n) (fun _ => false) fun y => depth_leaf (f y)

end DecisionTree

open DecisionTree

variable {n : ℕ}

/-- The decision-tree complexity `D(f)` of a Boolean function `f` on `n` variables: the least
depth of a decision tree that computes `f`. -/
noncomputable def decisionTreeDepth (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d | ∃ T : DecisionTree n, T.eval = f ∧ T.depth ≤ d}

/-- `D(f) ≤ d` exactly when a decision tree of depth at most `d` computes `f`. -/
theorem decisionTreeDepth_le_iff {f : (Fin n → Bool) → Bool} {d : ℕ} :
    decisionTreeDepth f ≤ d ↔ ∃ T : DecisionTree n, T.eval = f ∧ T.depth ≤ d := by
  have hne : {d | ∃ T : DecisionTree n, T.eval = f ∧ T.depth ≤ d}.Nonempty :=
    let ⟨T, hT, hd⟩ := exists_eval_eq_and_depth_eq f
    ⟨n, T, hT, hd.le⟩
  have hIci := Nat.eq_Ici_of_nonempty_of_upward_closed hne
    fun _ _ h ⟨T, hT, hd⟩ => ⟨T, hT, hd.trans h⟩
  rw [decisionTreeDepth, ← Set.mem_Ici, ← hIci]
  exact Iff.rfl

/-- The decision-tree complexity of the function that a tree computes is at most the depth of
the tree. -/
theorem DecisionTree.decisionTreeDepth_eval_le_depth (T : DecisionTree n) :
    decisionTreeDepth T.eval ≤ T.depth :=
  decisionTreeDepth_le_iff.2 ⟨T, rfl, le_rfl⟩

/-- Some decision tree of depth exactly `D(f)` computes `f`. -/
theorem DecisionTree.exists_eval_eq_and_depth_eq_decisionTreeDepth
    (f : (Fin n → Bool) → Bool) :
    ∃ T : DecisionTree n, T.eval = f ∧ T.depth = decisionTreeDepth f := by
  obtain ⟨T, rfl, hd⟩ := decisionTreeDepth_le_iff.1 (le_refl (decisionTreeDepth f))
  exact ⟨T, rfl, le_antisymm hd T.decisionTreeDepth_eval_le_depth⟩

/-- If fixing the variables of `S` to the values of any input `a` leaves a function of
decision-tree complexity at most `d`, then `D(f) ≤ #S + d`: a tree first queries the variables of
`S` and then computes the function that the answers leave. -/
theorem decisionTreeDepth_le_card_add {f : (Fin n → Bool) → Bool} (S : Finset (Fin n)) {d : ℕ}
    (h : ∀ a : Fin n → Bool, decisionTreeDepth (fun y => f (S.piecewise a y)) ≤ d) :
    decisionTreeDepth f ≤ S.card + d := by
  choose T hT hd using fun a : Fin n → Bool =>
    exists_eval_eq_and_depth_eq_decisionTreeDepth fun y => f (S.piecewise a y)
  refine decisionTreeDepth_le_iff.2 ⟨queryList S.toList (fun _ => false) T, ?_, ?_⟩
  · ext x
    simp only [eval_queryList, hT]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  · rw [← Finset.length_toList]
    exact depth_queryList_le _ _ fun a => (hd a).trans_le (h a)

/-- The decision-tree complexity of a Boolean function on `n` variables is at most `n`. -/
theorem decisionTreeDepth_le (f : (Fin n → Bool) → Bool) : decisionTreeDepth f ≤ n :=
  let ⟨T, hT, hd⟩ := exists_eval_eq_and_depth_eq f
  decisionTreeDepth_le_iff.2 ⟨T, hT, hd.le⟩

/-- The decision-tree complexity of a Boolean function is `0` exactly when the function is
constant. -/
theorem decisionTreeDepth_eq_zero_iff {f : (Fin n → Bool) → Bool} :
    decisionTreeDepth f = 0 ↔ ∃ b, f = fun _ => b := by
  rw [← Nat.le_zero, decisionTreeDepth_le_iff]
  constructor
  · rintro ⟨T, rfl, hd⟩
    obtain ⟨b, rfl⟩ := depth_eq_zero_iff.1 (Nat.le_zero.1 hd)
    exact ⟨b, by ext x; simp⟩
  · rintro ⟨b, rfl⟩
    exact ⟨leaf b, by ext x; simp, by simp⟩

/-- A constant Boolean function has decision-tree complexity `0`. -/
@[simp]
theorem decisionTreeDepth_const (b : Bool) :
    decisionTreeDepth (fun _ : Fin n → Bool => b) = 0 :=
  decisionTreeDepth_eq_zero_iff.2 ⟨b, rfl⟩

end TauCeti
