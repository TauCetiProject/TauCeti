/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.OrderProperty
public import TauCeti.Statistics.Learning.Online.Littlestone
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import TauCeti.Statistics.Learning.Online.LittlestoneDim

/-!
# Special trees and the tree bound

A special tree of height `t` in a graph `G` consists of leaves `a η`, indexed by the branches
`η : Fin t → Bool`, and internal nodes `b ν`, indexed by the prefixes `ν` of these branches, such
that the leaf on the branch `η` is adjacent to the node at level `i` of that branch exactly when
`η i = true`. Prefixes are encoded as lists, `ν = (List.ofFn η).take i`. The nodes are vertices of
the whole graph; `SimpleGraph.HasSpecialTreeIn G X t` asks in addition that every leaf lies in
the set `X`.

Special trees are shattered trees, in the sense of `Set.IsShatteredTree`, of the class of
adjacency classifiers `fun y ↦ decide (G.Adj x y)` of the leaves `x ∈ X`; the recursive
description and the truncation of special trees are transported from that development.

The tree bound says that special trees are short in graphs without the order property: a special
tree of height `2 ^ k - 1` gives the `k`-order property. A graph without the `k`-order property
therefore has no special tree of any height `t ≥ 2 ^ k - 1`; this bounds the heights of the trees
that occur in the extraction of good sets for the stable regularity lemma.

## Main definitions

* `SimpleGraph.HasSpecialTreeIn G X t`: `G` has a special tree of height `t` with leaves in `X`.
* `SimpleGraph.HasSpecialTree G t`: `G` has a special tree of height `t`.

## Main statements

* `SimpleGraph.hasSpecialTreeIn_iff_exists_isShatteredTree`: special trees with leaves in `X`
  are the shattered trees of the adjacency classifiers of the vertices of `X`.
* `SimpleGraph.hasSpecialTreeIn_zero`, `SimpleGraph.hasSpecialTreeIn_succ`: the recursive
  description of special trees. A tree of height `0` is a leaf; a tree of height `t + 1` is a root
  `y` together with two trees of height `t`, whose leaves are the non-neighbours and the
  neighbours of `y`.
* `SimpleGraph.hasSpecialTree_zero`, `SimpleGraph.hasSpecialTree_one`: a graph has a special tree
  of height `0` exactly when it has a vertex, and one of height `1` exactly when it has an edge.
* `SimpleGraph.HasSpecialTree.hasOrderProperty`: a special tree of height `2 ^ k - 1` gives the
  `k`-order property.
* `SimpleGraph.not_hasSpecialTree_of_not_hasOrderProperty`: the tree bound. A graph without the
  `k`-order property has no special tree of height `t ≥ 2 ^ k - 1`.

## Implementation notes

The tree bound is proved through a recursive description of special trees whose internal nodes
are also restricted, to a set `Y`. The order property is extracted one pair at a time. Fix a leaf
`x` and colour each internal node by its adjacency to `x`. A tree of height `2 ^ (k + 1) - 1`
contains a tree of height `2 ^ k` with all its nodes of the same colour, by a Ramsey argument on
the two subtrees of the root. Let `y` be the root of this tree. If all its nodes are adjacent to
`x`, the order property of length `k` found in the left subtree of `y` extends by the pair
`(x, y)` at the front; otherwise the one found in the right subtree extends by `(x, y)` at the
back.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551-1585, Definition 2.11 (special trees).
* M. Malliaris and S. Shelah, *Notes on the stable regularity lemma*, Bull. Symb. Log. 27 (2021),
  no. 4, 415-425, Fact 1.7(1) (the tree bound, with height `2 ^ (k + 2) - 2`).
* W. Hodges, *Model theory*, Cambridge University Press, 1993, Lemma 6.7.9 (binary trees give
  ladders).
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- `G` has a special tree of height `t` with leaves in `X`: there are leaves `a η ∈ X`, indexed by
the branches `η : Fin t → Bool`, and internal nodes `b ν`, indexed by the prefixes
`ν = (List.ofFn η).take i` of the branches, such that `a η` is adjacent to the node at level `i` of
its branch exactly when `η i = true`. The internal nodes are arbitrary vertices of `G`. -/
def HasSpecialTreeIn (X : Set V) (t : ℕ) : Prop :=
  ∃ (a : (Fin t → Bool) → V) (b : List Bool → V), (∀ η, a η ∈ X) ∧
    ∀ η (i : Fin t), G.Adj (a η) (b ((List.ofFn η).take i)) ↔ η i = true

/-- `G` has a special tree of height `t`: there are leaves `a η`, indexed by the branches
`η : Fin t → Bool`, and internal nodes `b ν`, indexed by the prefixes `ν = (List.ofFn η).take i`
of the branches, such that `a η` is adjacent to the node at level `i` of its branch exactly when
`η i = true`. -/
def HasSpecialTree (t : ℕ) : Prop :=
  ∃ (a : (Fin t → Bool) → V) (b : List Bool → V),
    ∀ η (i : Fin t), G.Adj (a η) (b ((List.ofFn η).take i)) ↔ η i = true

variable {G} in
/-- The defining property of `SimpleGraph.HasSpecialTreeIn`. -/
theorem hasSpecialTreeIn_iff {X : Set V} {t : ℕ} : G.HasSpecialTreeIn X t ↔
    ∃ (a : (Fin t → Bool) → V) (b : List Bool → V), (∀ η, a η ∈ X) ∧
      ∀ η (i : Fin t), G.Adj (a η) (b ((List.ofFn η).take i)) ↔ η i = true :=
  Iff.rfl

variable {G} in
/-- The defining property of `SimpleGraph.HasSpecialTree`. -/
theorem hasSpecialTree_iff {t : ℕ} : G.HasSpecialTree t ↔
    ∃ (a : (Fin t → Bool) → V) (b : List Bool → V),
      ∀ η (i : Fin t), G.Adj (a η) (b ((List.ofFn η).take i)) ↔ η i = true :=
  Iff.rfl

variable {G} {X Y : Set V} {s t k : ℕ}

/-- A special tree with leaves anywhere is a special tree. -/
@[simp]
theorem hasSpecialTreeIn_univ : G.HasSpecialTreeIn Set.univ t ↔ G.HasSpecialTree t := by
  simp [HasSpecialTreeIn, HasSpecialTree]

/-- A special tree with leaves in some set is a special tree. -/
theorem HasSpecialTreeIn.hasSpecialTree (h : G.HasSpecialTreeIn X t) : G.HasSpecialTree t := by
  obtain ⟨a, b, -, hab⟩ := h
  exact ⟨a, b, hab⟩

/-- Special trees with leaves in `X` have their leaves in every superset of `X`. -/
theorem HasSpecialTreeIn.mono (h : G.HasSpecialTreeIn X t) (hXY : X ⊆ Y) :
    G.HasSpecialTreeIn Y t := by
  obtain ⟨a, b, ha, hab⟩ := h
  exact ⟨a, b, fun η ↦ hXY (ha η), hab⟩

/-- A special tree of height `0` with leaves in `X` is a single leaf, a point of `X`. -/
@[simp]
theorem hasSpecialTreeIn_zero : G.HasSpecialTreeIn X 0 ↔ X.Nonempty := by
  constructor
  · rintro ⟨a, -, ha, -⟩
    exact ⟨_, ha Fin.elim0⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ ↦ x, fun _ ↦ x, fun _ ↦ hx, fun _ i ↦ i.elim0⟩

/-- A special tree of height `t` with leaves in `X` is a tree `b` shattered to depth `t` by the
adjacency classifiers `fun y ↦ decide (G.Adj x y)` of the vertices `x ∈ X`: the leaf on the
branch `η` is a vertex whose classifier follows `η` along `b`. -/
theorem hasSpecialTreeIn_iff_exists_isShatteredTree [DecidableRel G.Adj] :
    G.HasSpecialTreeIn X t ↔
      ∃ b, ((fun x y ↦ decide (G.Adj x y)) '' X).IsShatteredTree t b := by
  have hdec (p : Prop) [Decidable p] (v : Bool) : decide p = v ↔ (p ↔ v = true) := by
    cases v <;> simp
  simp only [Set.IsShatteredTree.iff_forall, Set.exists_mem_image, hdec]
  constructor
  · rintro ⟨a, b, ha, hab⟩
    exact ⟨b, fun η ↦ ⟨a η, ha η, hab η⟩⟩
  · rintro ⟨b, hb⟩
    choose a ha hab using hb
    exact ⟨a, b, ha, hab⟩

/-- A special tree of height `t + 1` with leaves in `X` is a root `y` together with two special
trees of height `t`: the left one with leaves in `X` not adjacent to `y`, the right one with leaves
in `X` adjacent to `y`. -/
theorem hasSpecialTreeIn_succ : G.HasSpecialTreeIn X (t + 1) ↔
    ∃ y, G.HasSpecialTreeIn (X \ G.neighborSet y) t ∧
      G.HasSpecialTreeIn (X ∩ G.neighborSet y) t := by
  classical
  -- The members of the class of `X` with label `v` at `y` are the classifiers of the vertices
  -- of `X` adjacent to `y` exactly when `v = true`.
  have hsep (y : V) (v : Bool) : {h ∈ (fun x y ↦ decide (G.Adj x y)) '' X | h y = v} =
      (fun x y ↦ decide (G.Adj x y)) '' {x ∈ X | (G.Adj y x ↔ v = true)} := by
    ext h
    simp only [Set.mem_sep_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨hx, by simp [G.adj_comm]⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      cases v <;> simpa [G.adj_comm] using hxy
  simp only [hasSpecialTreeIn_iff_exists_isShatteredTree, Set.exists_isShatteredTree_succ_iff,
    Bool.forall_bool, hsep]
  simp [Set.sdiff_eq, Set.inter_def, Set.compl_def]

/-- Special trees are antitone in the height: cutting the branches of a special tree gives a
special tree of smaller height. -/
theorem HasSpecialTreeIn.anti (h : G.HasSpecialTreeIn X t) (hst : s ≤ t) :
    G.HasSpecialTreeIn X s := by
  classical
  obtain ⟨b, hb⟩ := hasSpecialTreeIn_iff_exists_isShatteredTree.1 h
  exact hasSpecialTreeIn_iff_exists_isShatteredTree.2 ⟨b, hb.of_le hst⟩

/-- Special trees are antitone in the height. -/
theorem HasSpecialTree.anti (h : G.HasSpecialTree t) (hst : s ≤ t) : G.HasSpecialTree s :=
  hasSpecialTreeIn_univ.1 ((hasSpecialTreeIn_univ.2 h).anti hst)

/-- A graph has a special tree of height `0` exactly when it has a vertex. -/
@[simp]
theorem hasSpecialTree_zero : G.HasSpecialTree 0 ↔ Nonempty V := by
  rw [← hasSpecialTreeIn_univ, hasSpecialTreeIn_zero, Set.nonempty_iff_univ_nonempty]

/-- A graph has a special tree of height `1` exactly when it has an edge `y ~ z`: the root `y`,
the left leaf `y` (as `¬ y ~ y`) and the right leaf `z`. -/
@[simp]
theorem hasSpecialTree_one : G.HasSpecialTree 1 ↔ G ≠ ⊥ := by
  rw [← hasSpecialTreeIn_univ, hasSpecialTreeIn_succ, ne_bot_iff_exists_adj]
  simp only [hasSpecialTreeIn_zero]
  constructor
  · rintro ⟨y, -, z, hz⟩
    exact ⟨y, z, hz.2⟩
  · rintro ⟨y, z, hyz⟩
    exact ⟨y, ⟨y, Set.mem_univ y, G.notMem_neighborSet_self⟩, z, Set.mem_univ z, hyz⟩

/-! ### The tree bound -/

variable (G) in
/-- A special tree of height `n` with leaves in `X` and internal nodes in `Y`, described
recursively as in `SimpleGraph.hasSpecialTreeIn_succ`. -/
private def SpecialTreeOn : ℕ → Set V → Set V → Prop
  | 0, X, _ => X.Nonempty
  | n + 1, X, Y => ∃ y ∈ Y, SpecialTreeOn n (X \ G.neighborSet y) Y ∧
      SpecialTreeOn n (X ∩ G.neighborSet y) Y

/-- A special tree has a leaf. -/
private theorem SpecialTreeOn.nonempty {n : ℕ} (h : SpecialTreeOn G n X Y) : X.Nonempty := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    obtain ⟨y, -, h₀, -⟩ := h
    exact (ih h₀).mono Set.sdiff_subset

/-- Enlarging the sets of allowed leaves and nodes keeps a special tree. -/
private theorem SpecialTreeOn.mono {n : ℕ} {X' Y' : Set V} (h : SpecialTreeOn G n X Y)
    (hX : X ⊆ X') (hY : Y ⊆ Y') : SpecialTreeOn G n X' Y' := by
  induction n generalizing X X' with
  | zero => exact Set.Nonempty.mono hX h
  | succ n ih =>
    obtain ⟨y, hy, h₀, h₁⟩ := h
    exact ⟨y, hY hy, ih h₀ (Set.sdiff_subset_sdiff_left hX),
      ih h₁ (Set.inter_subset_inter_left _ hX)⟩

/-- A special tree with leaves in `X` is a special tree with leaves in `X` and nodes anywhere. -/
private theorem HasSpecialTreeIn.specialTreeOn (h : G.HasSpecialTreeIn X t) :
    SpecialTreeOn G t X Set.univ := by
  induction t generalizing X with
  | zero => exact hasSpecialTreeIn_zero.1 h
  | succ t ih =>
    obtain ⟨y, h₀, h₁⟩ := hasSpecialTreeIn_succ.1 h
    exact ⟨y, Set.mem_univ y, ih h₀, ih h₁⟩

/-- The Ramsey step: colour the internal nodes of a special tree of height `n` by their adjacency
to `x`. If `p + q ≤ n + 1`, there is a special tree of height `p` with leaves in `X` and all nodes
adjacent to `x`, or one of height `q` with leaves in `X` and no node adjacent to `x`. -/
private theorem SpecialTreeOn.ramsey (x : V) {n : ℕ} (h : SpecialTreeOn G n X Y) {p q : ℕ}
    (hpq : p + q ≤ n + 1) :
    SpecialTreeOn G p X (Y ∩ G.neighborSet x) ∨ SpecialTreeOn G q X (Y \ G.neighborSet x) := by
  induction n generalizing X p q with
  | zero =>
    obtain rfl | rfl : p = 0 ∨ q = 0 := by omega
    · exact Or.inl h
    · exact Or.inr h
  | succ n ih =>
    obtain _ | p := p
    · exact Or.inl h.nonempty
    obtain _ | q := q
    · exact Or.inr h.nonempty
    obtain ⟨y, hy, h₀, h₁⟩ := h
    by_cases hxy : y ∈ G.neighborSet x
    · -- The root is adjacent to `x`: two subtrees of height `p` with nodes adjacent to `x` join
      -- under it, and otherwise one subtree has a tree of height `q + 1` of the other colour.
      rcases ih h₀ (p := p) (q := q + 1) (by omega) with h₀ | h₀
      · rcases ih h₁ (p := p) (q := q + 1) (by omega) with h₁ | h₁
        · exact Or.inl ⟨y, ⟨hy, hxy⟩, h₀, h₁⟩
        · exact Or.inr (h₁.mono Set.inter_subset_left subset_rfl)
      · exact Or.inr (h₀.mono Set.sdiff_subset subset_rfl)
    · rcases ih h₀ (p := p + 1) (q := q) (by omega) with h₀ | h₀
      · exact Or.inl (h₀.mono Set.sdiff_subset subset_rfl)
      · rcases ih h₁ (p := p + 1) (q := q) (by omega) with h₁ | h₁
        · exact Or.inl (h₁.mono Set.inter_subset_left subset_rfl)
        · exact Or.inr ⟨y, ⟨hy, hxy⟩, h₀, h₁⟩

/-- A special tree of height `2 ^ k - 1` with leaves in `X` and nodes in `Y` gives the `k`-order
property with the vertices `a i` in `X` and `b j` in `Y`. -/
private theorem SpecialTreeOn.exists_orderProperty (h : SpecialTreeOn G (2 ^ k - 1) X Y) :
    ∃ a b : Fin k → V, (∀ i, a i ∈ X) ∧ (∀ j, b j ∈ Y) ∧
      ∀ i j, i < j → G.Adj (a i) (b j) ∧ ¬ G.Adj (a j) (b i) := by
  induction k generalizing X Y with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := h.nonempty
    have hk : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
    rcases h.ramsey x (p := 2 ^ k) (q := 2 ^ k) (by rw [pow_succ]; omega) with h | h
    · -- All nodes are adjacent to `x`: put `(x, y)` in front of the pattern found in the left
      -- subtree of the root `y`, whose leaves are not adjacent to `y`.
      rw [← hk] at h
      obtain ⟨y, ⟨hy, -⟩, h₀, -⟩ := h
      obtain ⟨a, b, ha, hb, hab⟩ := ih h₀
      refine ⟨Fin.cons x a, Fin.cons y b, Fin.cases hx fun i ↦ (ha i).1,
        Fin.cases hy fun j ↦ (hb j).1, fun i j hij ↦ ?_⟩
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero i)
      | succ j =>
        induction i using Fin.cases with
        | zero => exact ⟨by simpa using (hb j).2, by simpa [G.adj_comm] using (ha j).2⟩
        | succ i => simpa using hab i j (Fin.succ_lt_succ_iff.1 hij)
    · -- No node is adjacent to `x`: put `(x, y)` after the pattern found in the right subtree of
      -- the root `y`, whose leaves are adjacent to `y`.
      rw [← hk] at h
      obtain ⟨y, ⟨hy, -⟩, -, h₁⟩ := h
      obtain ⟨a, b, ha, hb, hab⟩ := ih h₁
      refine ⟨Fin.snoc a x, Fin.snoc b y,
        Fin.lastCases (by simpa using hx) fun i ↦ by simpa using (ha i).1,
        Fin.lastCases (by simpa using hy) fun j ↦ by simpa using (hb j).1, fun i j hij ↦ ?_⟩
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i => exact ⟨by simpa [G.adj_comm] using (ha i).2, by simpa using (hb i).2⟩
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.le_last _))
        | cast i => simpa using hab i j (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- A special tree of height `2 ^ k - 1` gives the `k`-order property. -/
theorem HasSpecialTree.hasOrderProperty (h : G.HasSpecialTree (2 ^ k - 1)) :
    G.HasOrderProperty k := by
  obtain ⟨a, b, -, -, hab⟩ := (hasSpecialTreeIn_univ.2 h).specialTreeOn.exists_orderProperty
  exact (hasOrderProperty_iff G).2 ⟨a, b, hab⟩

/-- The tree bound: a graph without the `k`-order property has no special tree of height
`t ≥ 2 ^ k - 1`. -/
theorem not_hasSpecialTree_of_not_hasOrderProperty (h : ¬ G.HasOrderProperty k)
    (ht : 2 ^ k - 1 ≤ t) : ¬ G.HasSpecialTree t :=
  fun hT ↦ h (hT.anti ht).hasOrderProperty

end SimpleGraph
