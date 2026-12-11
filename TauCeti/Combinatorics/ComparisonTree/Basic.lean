/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Fin.Basic
import Mathlib.Order.Lattice.Nat
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Comparison trees

A comparison tree on `n` items with outputs in `α` is a binary tree whose inner nodes each compare
two items and whose leaves carry outputs. It is the model in which lower bounds for sorting and
selection by pairwise comparisons are proved: such a bound says that every tree solving a problem
has a long branch.

A node `CompTree.node i j l r` asks whether item `i` is smaller than item `j`; the inputs for which
it is follow `l`, all others, ties included, follow `r`. A tree is evaluated on any
`x : Fin n → β` with `β` a linear order, `x i` being the value of item `i`. Its output
`CompTree.eval` is the label of the leaf reached, its cost `CompTree.cost` is the number of nodes
passed on the way, and its depth `CompTree.depth` is the largest number of nodes on any branch,
whether or not some input follows that branch.

Only the relative order of the values matters: composing the input with a strictly monotone map
changes neither output nor cost. Hence on an input with pairwise different values a tree behaves as
on the ranking `(Tuple.sort x).symm` of that input, which gives item `i` the number of items with a
smaller value as its rank (`Tuple.val_sort_symm_apply`). Composing with a strictly antitone map, in
particular reversing a ranking, amounts to swapping the two items at every node
(`CompTree.reverse`). The operations `CompTree.map` and `CompTree.bind` relabel leaves and
compose trees, respectively.

## Main definitions

* `TauCeti.CompTree n α`: comparison trees on `n` items with outputs in `α`.
* `TauCeti.CompTree.eval`, `TauCeti.CompTree.cost`: the output and the number of comparisons made
  on an input.
* `TauCeti.CompTree.depth`: the largest number of comparisons on any branch.
* `TauCeti.CompTree.reverse`: the tree in which every comparison `(i, j)` becomes `(j, i)`.
* `TauCeti.CompTree.map`, `TauCeti.CompTree.bind`: relabel leaves and compose trees.

## Main results

* `TauCeti.CompTree.cost_le_depth`: the cost on every input is at most the depth.
* `TauCeti.CompTree.eval_bind`, `TauCeti.CompTree.cost_bind`: composition evaluates the selected
  continuation and adds its cost.
* `TauCeti.CompTree.depth_bind_le`: a uniform continuation depth bound bounds composition depth.
* `TauCeti.CompTree.depth_bind`: continuations of equal depth `d` add `d` to the depth.
* `TauCeti.CompTree.exists_comparison_certificate`: comparisons on a computation suffice to
  reproduce its output.
* `TauCeti.CompTree.eval_comp_of_strictMono`, `TauCeti.CompTree.cost_comp_of_strictMono`: output
  and cost are invariant under strictly monotone maps of the values.
* `TauCeti.CompTree.eval_sort_symm`, `TauCeti.CompTree.cost_sort_symm`: on an injective input,
  output and cost are those on its ranking.
* `TauCeti.CompTree.exists_prune`: for a nonempty set `A` of inputs, some tree has the same output
  and the same cost as `t` on every input in `A`, and its depth is the largest cost of `t` on `A`.
* `TauCeti.CompTree.eval_reverse`, `TauCeti.CompTree.cost_reverse`: the reversed tree on a ranking
  `σ` behaves as the original tree on the reversed ranking `i ↦ n - 1 - σ i`.

## References

* Jeff Erickson, *Algorithms*, lecture notes, Lecture 12, "Lower Bounds", §12.2 and §12.5
  (revision of Fall 2013): the comparison tree model.
-/

public section

namespace TauCeti

universe u

/-- A comparison tree on `n` items with outputs in `α`. A leaf `leaf a` outputs `a`. A node
`node i j l r` compares item `i` with item `j`: inputs in which item `i` is smaller than item `j`
continue in `l`, all other inputs continue in `r`. -/
inductive CompTree (n : ℕ) (α : Type u) : Type u
  /-- The leaf with output `a`. -/
  | leaf (a : α)
  /-- The node comparing item `i` with item `j`, continuing in `l` when item `i` is smaller and in
  `r` otherwise. -/
  | node (i j : Fin n) (l r : CompTree n α)

namespace CompTree

variable {n : ℕ} {α : Type u} {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- The output of a comparison tree on the input `x : Fin n → β`, where `x i` is the value of
item `i`: the label of the leaf reached by following, at every node `node i j l r`, the subtree
`l` when `x i < x j` and the subtree `r` otherwise. -/
def eval : CompTree n α → (Fin n → β) → α
  | leaf a, _ => a
  | node i j l r, x => if x i < x j then l.eval x else r.eval x

/-- The cost of a comparison tree on the input `x : Fin n → β`: the number of nodes on the branch
that `x` follows, that is, the number of comparisons made on `x`. -/
def cost : CompTree n α → (Fin n → β) → ℕ
  | leaf _, _ => 0
  | node i j l r, x => (if x i < x j then l.cost x else r.cost x) + 1

/-- The depth of a comparison tree: the largest number of nodes on a branch, including branches
that no input follows. -/
def depth : CompTree n α → ℕ
  | leaf _ => 0
  | node _ _ l r => max l.depth r.depth + 1

/-- The reversal of a comparison tree: every comparison `(i, j)` is replaced by `(j, i)`, keeping
the two subtrees in place. -/
def reverse : CompTree n α → CompTree n α
  | leaf a => leaf a
  | node i j l r => node j i l.reverse r.reverse

@[simp]
theorem eval_leaf (a : α) (x : Fin n → β) : (leaf a : CompTree n α).eval x = a := by
  rw [eval]

@[simp]
theorem eval_node (i j : Fin n) (l r : CompTree n α) (x : Fin n → β) :
    (node i j l r).eval x = if x i < x j then l.eval x else r.eval x := by
  rw [eval]

@[simp]
theorem cost_leaf (a : α) (x : Fin n → β) : (leaf a : CompTree n α).cost x = 0 := by
  rw [cost]

@[simp]
theorem cost_node (i j : Fin n) (l r : CompTree n α) (x : Fin n → β) :
    (node i j l r).cost x = (if x i < x j then l.cost x else r.cost x) + 1 := by
  rw [cost]

@[simp]
theorem depth_leaf (a : α) : (leaf a : CompTree n α).depth = 0 := by
  rw [depth]

@[simp]
theorem depth_node (i j : Fin n) (l r : CompTree n α) :
    (node i j l r).depth = max l.depth r.depth + 1 := by
  rw [depth]

@[simp]
theorem reverse_leaf (a : α) : (leaf a : CompTree n α).reverse = leaf a := by
  rw [reverse]

@[simp]
theorem reverse_node (i j : Fin n) (l r : CompTree n α) :
    (node i j l r).reverse = node j i l.reverse r.reverse := by
  rw [reverse]

/-- The number of comparisons made on any input is at most the depth. -/
theorem cost_le_depth (t : CompTree n α) (x : Fin n → β) : t.cost x ≤ t.depth := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr =>
    simp only [cost_node, depth_node]
    split_ifs <;> omega

/-! ### Relabelling and composition -/

/-- Relabel every leaf using `f`, leaving the comparisons unchanged. -/
def map {δ : Type*} (f : α → δ) : CompTree n α → CompTree n δ
  | leaf a => leaf (f a)
  | node i j l r => node i j (l.map f) (r.map f)

@[simp]
theorem map_leaf {δ : Type*} (f : α → δ) (a : α) : (leaf a : CompTree n α).map f =
    leaf (f a) := (rfl)

@[simp]
theorem map_node {δ : Type*} (f : α → δ) (i j : Fin n) (l r : CompTree n α) :
    (node i j l r).map f = node i j (l.map f) (r.map f) := (rfl)

/-- Relabelling by the identity leaves the tree unchanged. -/
@[simp]
theorem map_id (t : CompTree n α) : t.map id = t := by
  induction t <;> simp_all

/-- Successive relabellings compose their label functions. -/
@[simp]
theorem map_map {δ ε : Type*} (t : CompTree n α) (f : α → δ) (g : δ → ε) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t <;> simp_all

/-- Reversing comparisons commutes with relabelling leaves. -/
@[simp]
theorem reverse_map {δ : Type*} (t : CompTree n α) (f : α → δ) :
    (t.map f).reverse = t.reverse.map f := by
  induction t <;> simp_all

/-- Relabelling applies `f` to the output. -/
@[simp]
theorem eval_map {δ : Type*} (f : α → δ) (t : CompTree n α) (x : Fin n → β) :
    (t.map f).eval x = f (t.eval x) := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [ihl, ihr]; split_ifs <;> rfl

/-- Relabelling does not change the number of comparisons made. -/
@[simp]
theorem cost_map {δ : Type*} (f : α → δ) (t : CompTree n α) (x : Fin n → β) :
    (t.map f).cost x = t.cost x := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [ihl, ihr]

/-- Relabelling does not change the depth. -/
@[simp]
theorem depth_map {δ : Type*} (f : α → δ) (t : CompTree n α) : (t.map f).depth = t.depth := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [ihl, ihr]

/-- Replace each leaf labelled `a` with the tree `f a`. -/
def bind {δ : Type*} : CompTree n α → (α → CompTree n δ) → CompTree n δ
  | leaf a, f => f a
  | node i j l r, f => node i j (l.bind f) (r.bind f)

@[simp]
theorem bind_leaf {δ : Type*} (a : α) (f : α → CompTree n δ) :
    (leaf a : CompTree n α).bind f = f a := (rfl)

@[simp]
theorem bind_node {δ : Type*} (i j : Fin n) (l r : CompTree n α)
    (f : α → CompTree n δ) :
    (node i j l r).bind f = node i j (l.bind f) (r.bind f) := (rfl)

/-- Replacing each leaf by itself leaves the tree unchanged. -/
@[simp]
theorem bind_leaf_right (t : CompTree n α) : t.bind leaf = t := by
  induction t <;> simp_all

/-- Tree composition is associative. -/
@[simp]
theorem bind_assoc {δ ε : Type*} (t : CompTree n α) (f : α → CompTree n δ)
    (g : δ → CompTree n ε) : (t.bind f).bind g = t.bind (fun a => (f a).bind g) := by
  induction t <;> simp_all

/-- Relabelling a composite relabels each continuation. -/
@[simp]
theorem map_bind {δ ε : Type*} (t : CompTree n α) (f : α → CompTree n δ) (g : δ → ε) :
    (t.bind f).map g = t.bind (fun a => (f a).map g) := by
  induction t <;> simp_all

/-- Composing after relabelling selects continuations with the relabelled output. -/
@[simp]
theorem bind_map {δ ε : Type*} (t : CompTree n α) (f : α → δ) (g : δ → CompTree n ε) :
    (t.map f).bind g = t.bind (g ∘ f) := by
  induction t <;> simp_all

/-- Relabelling is composition with a leaf for each new label. -/
theorem map_eq_bind {δ : Type*} (t : CompTree n α) (f : α → δ) :
    t.map f = t.bind (leaf ∘ f) := by
  induction t <;> simp_all

/-- Reversing a composite reverses the initial tree and every continuation. -/
@[simp]
theorem reverse_bind {δ : Type*} (t : CompTree n α) (f : α → CompTree n δ) :
    (t.bind f).reverse = t.reverse.bind (fun a => (f a).reverse) := by
  induction t <;> simp_all

/-- Composition first evaluates `t` and then the tree selected by its output. -/
@[simp]
theorem eval_bind {δ : Type*} (t : CompTree n α) (f : α → CompTree n δ) (x : Fin n → β) :
    (t.bind f).eval x = (f (t.eval x)).eval x := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [ihl, ihr]; split_ifs <;> rfl

/-- The cost of composition is the sum of the costs of the two evaluations. -/
@[simp]
theorem cost_bind {δ : Type*} (t : CompTree n α) (f : α → CompTree n δ) (x : Fin n → β) :
    (t.bind f).cost x = t.cost x + (f (t.eval x)).cost x := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr =>
    simp only [bind_node, cost_node, eval_node, ihl, ihr]
    split_ifs <;> omega

/-- If every continuation has depth at most `d`, composition adds at most `d` to the depth. -/
theorem depth_bind_le {δ : Type*} (t : CompTree n α) (f : α → CompTree n δ) {d : ℕ}
    (hf : ∀ a, (f a).depth ≤ d) : (t.bind f).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simpa using hf a
  | node i j l r ihl ihr => simp only [bind_node, depth_node]; omega

/-- If every continuation has depth `d`, composition adds exactly `d` to the depth. -/
theorem depth_bind {δ : Type*} (t : CompTree n α) (f : α → CompTree n δ) {d : ℕ}
    (hf : ∀ a, (f a).depth = d) : (t.bind f).depth = t.depth + d := by
  induction t with
  | leaf a => simpa using hf a
  | node i j l r ihl ihr => simp only [bind_node, depth_node, ihl, ihr]; omega

/-! ### Invariance under order-preserving and order-reversing maps -/

/-- Composing the input with a strictly monotone map does not change the output. -/
theorem eval_comp_of_strictMono {f : β → γ} (hf : StrictMono f) (t : CompTree n α)
    (x : Fin n → β) : t.eval (f ∘ x) = t.eval x := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [hf.lt_iff_lt, ihl, ihr]

/-- Composing the input with a strictly monotone map does not change the cost. -/
theorem cost_comp_of_strictMono {f : β → γ} (hf : StrictMono f) (t : CompTree n α)
    (x : Fin n → β) : t.cost (f ∘ x) = t.cost x := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [hf.lt_iff_lt, ihl, ihr]

/-- On an input with pairwise different values, the output is the output on the ranking of the
input, which gives item `i` the number of items with a smaller value as its rank
(`Tuple.val_sort_symm_apply`). -/
theorem eval_sort_symm {x : Fin n → β} (hx : Function.Injective x) (t : CompTree n α) :
    t.eval ⇑(Tuple.sort x).symm = t.eval x := by
  have h : (x ∘ Tuple.sort x) ∘ ⇑(Tuple.sort x).symm = x := by
    ext i
    simp
  rw [← t.eval_comp_of_strictMono (Tuple.strictMono_comp_sort hx), h]

/-- On an input with pairwise different values, the cost is the cost on the ranking of the input,
which gives item `i` the number of items with a smaller value as its rank
(`Tuple.val_sort_symm_apply`). -/
theorem cost_sort_symm {x : Fin n → β} (hx : Function.Injective x) (t : CompTree n α) :
    t.cost ⇑(Tuple.sort x).symm = t.cost x := by
  have h : (x ∘ Tuple.sort x) ∘ ⇑(Tuple.sort x).symm = x := by
    ext i
    simp
  rw [← t.cost_comp_of_strictMono (Tuple.strictMono_comp_sort hx), h]

/-- Reversing a tree twice gives it back. -/
@[simp]
theorem reverse_reverse (t : CompTree n α) : t.reverse.reverse = t := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [ihl, ihr]

/-- Reversal of comparison trees is an involution. -/
theorem reverse_involutive : Function.Involutive (reverse : CompTree n α → CompTree n α) :=
  reverse_reverse

/-- Reversal does not change the depth. -/
@[simp]
theorem depth_reverse (t : CompTree n α) : t.reverse.depth = t.depth := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [ihl, ihr]

/-- Composing the input with a strictly antitone map gives the output of the reversed tree. -/
theorem eval_comp_of_strictAnti {f : β → γ} (hf : StrictAnti f) (t : CompTree n α)
    (x : Fin n → β) : t.eval (f ∘ x) = t.reverse.eval x := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [hf.lt_iff_gt, ihl, ihr]

/-- Composing the input with a strictly antitone map gives the cost of the reversed tree. -/
theorem cost_comp_of_strictAnti {f : β → γ} (hf : StrictAnti f) (t : CompTree n α)
    (x : Fin n → β) : t.cost (f ∘ x) = t.reverse.cost x := by
  induction t with
  | leaf a => simp
  | node i j l r ihl ihr => simp [hf.lt_iff_gt, ihl, ihr]

/-- The output of the reversed tree on a ranking `σ` is the output of the tree on the reversed
ranking `i ↦ n - 1 - σ i`. -/
theorem eval_reverse (t : CompTree n α) (σ : Equiv.Perm (Fin n)) :
    t.reverse.eval ⇑σ = t.eval ⇑(σ.trans Fin.revPerm) := by
  have hrev : ⇑(σ.trans Fin.revPerm) = Fin.rev ∘ ⇑σ := by
    ext i
    simp
  rw [hrev, t.eval_comp_of_strictAnti Fin.rev_strictAnti]

/-- The cost of the reversed tree on a ranking `σ` is the cost of the tree on the reversed ranking
`i ↦ n - 1 - σ i`. -/
theorem cost_reverse (t : CompTree n α) (σ : Equiv.Perm (Fin n)) :
    t.reverse.cost ⇑σ = t.cost ⇑(σ.trans Fin.revPerm) := by
  have hrev : ⇑(σ.trans Fin.revPerm) = Fin.rev ∘ ⇑σ := by
    ext i
    simp
  rw [hrev, t.cost_comp_of_strictAnti Fin.rev_strictAnti]

/-! ### Pruning -/

/-- For every set `A` of inputs there is a tree with the same output and cost as `t` on `A` whose
depth is at most every bound on the costs of `t` on `A`; the output `a` labels the leaf used when
`A` is empty. -/
private theorem exists_eqOn_depth_le (a : α) (t : CompTree n α) (A : Set (Fin n → β)) :
    ∃ t' : CompTree n α, (∀ x ∈ A, t'.eval x = t.eval x ∧ t'.cost x = t.cost x) ∧
      ∀ k, (∀ x ∈ A, t.cost x ≤ k) → t'.depth ≤ k := by
  induction t generalizing A with
  | leaf b => exact ⟨leaf b, fun _ _ => ⟨rfl, rfl⟩, fun k _ => by simp⟩
  | node i j l r ihl ihr =>
    obtain ⟨l', hl, hl'⟩ := ihl {x ∈ A | x i < x j}
    obtain ⟨r', hr, hr'⟩ := ihr {x ∈ A | ¬x i < x j}
    rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨leaf a, by simp, fun k _ => by simp⟩
    refine ⟨node i j l' r', fun x hx => ?_, fun k hk => ?_⟩
    · by_cases h : x i < x j
      · simp [h, hl x ⟨hx, h⟩]
      · simp [h, hr x ⟨hx, h⟩]
    · -- Every branch below the node is one comparison shorter than the bound `k ≥ 1`.
      have h₀ := hk x₀ hx₀
      rw [cost_node] at h₀
      have hl'' := hl' (k - 1) fun x hx => by
        have := hk x hx.1
        simp only [cost_node, hx.2, ite_true] at this
        omega
      have hr'' := hr' (k - 1) fun x hx => by
        have := hk x hx.1
        simp only [cost_node, hx.2, ite_false] at this
        omega
      rw [depth_node]
      omega

/-- Pruning: for a nonempty set `A` of inputs there is a tree with the same output and the same
cost as `t` on every input in `A` whose depth is the largest cost of `t` on an input in `A`. -/
theorem exists_prune (t : CompTree n α) {A : Set (Fin n → β)} (hA : A.Nonempty) :
    ∃ t' : CompTree n α, (∀ x ∈ A, t'.eval x = t.eval x ∧ t'.cost x = t.cost x) ∧
      ∃ x ∈ A, (∀ y ∈ A, t.cost y ≤ t.cost x) ∧ t'.depth = t.cost x := by
  have hbdd : BddAbove ((fun x => t.cost x) '' A) :=
    ⟨t.depth, by rintro _ ⟨x, -, rfl⟩; exact t.cost_le_depth x⟩
  obtain ⟨x, hx, hxs⟩ := Nat.sSup_mem (hA.image _) hbdd
  have hmax : ∀ y ∈ A, t.cost y ≤ t.cost x := fun y hy =>
    (le_csSup hbdd ⟨y, hy, rfl⟩).trans_eq hxs.symm
  obtain ⟨t', ht', hdepth⟩ := exists_eqOn_depth_le (t.eval x) t A
  refine ⟨t', ht', x, hx, hmax, le_antisymm (hdepth _ hmax) ?_⟩
  exact (ht' x hx).2 ▸ t'.cost_le_depth x

/-- The comparisons along the evaluation on `x` give a graph with at most `t.cost x` edges.
Agreement on those edges suffices to reproduce the output. -/
theorem exists_comparison_certificate {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    (t : CompTree n α) (x : Fin n → β) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ t.cost x ∧
      ∀ y : Fin n → γ, (∀ i j, G.Adj i j → (x i < x j ↔ y i < y j)) → t.eval y = t.eval x := by
  classical
  induction t with
  | leaf a => exact ⟨⊥, by simp, fun _ _ => by simp only [eval_leaf]⟩
  | node i j l r ihl ihr =>
    let s := if x i < x j then l else r
    have hs : ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ s.cost x ∧
        ∀ y : Fin n → γ, (∀ a b, G.Adj a b → (x a < x b ↔ y a < y b)) →
          s.eval y = s.eval x := by
      by_cases h : x i < x j <;> simp only [s, h, ite_true, ite_false] <;> assumption
    obtain ⟨G, hcard, hG⟩ := hs
    let E := SimpleGraph.edge i j
    refine ⟨G ⊔ E, ?_, ?_⟩
    · have hE : E.edgeSet.ncard ≤ 1 :=
        (Set.ncard_le_ncard SimpleGraph.edgeSet_edge_subset).trans_eq (Set.ncard_singleton _)
      have hcost : (node i j l r).cost x = s.cost x + 1 := by
        by_cases h : x i < x j <;> simp only [s, cost_node, h, ite_true, ite_false]
      rw [SimpleGraph.edgeSet_sup, hcost]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hcard hE)
    · intro y hy
      have hxy : x i < x j ↔ y i < y j := by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact hy i j (Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hij⟩))
      have he := hG y fun a b hab => hy a b (Or.inl hab)
      by_cases h : x i < x j
      · simpa only [s, eval_node, ite_eq_left h, ite_eq_left (hxy.mp h)] using he
      · simpa only [s, eval_node, ite_eq_right h, ite_eq_right (mt hxy.mpr h)] using he

end CompTree

end TauCeti
