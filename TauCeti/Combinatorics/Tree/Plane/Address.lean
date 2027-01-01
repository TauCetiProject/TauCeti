/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Nat
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.List.Lex
import TauCeti.Data.List.Modify
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Ulam–Harris addresses in plane trees

The vertices of a plane tree `t : TauCeti.PlaneTree α` are addressed in the Ulam–Harris way by
words of positive integers: the root is `[]`, and the `j`-th child of the vertex `u` is
`u ++ [j]`, for `1 ≤ j`. This file defines

* `TauCeti.PlaneTree.vertices`, the list of addresses of the vertices in depth-first order,
  together with `TauCeti.PlaneForest.verticesFrom` for a forest whose trees are numbered from a
  given index;
* `TauCeti.TreeVertex`, the vertices of a plane tree as a type;
* `TauCeti.PlaneTree.fringe?`, the fringe subtree rooted at an address (`none` off the vertices),
  and `TauCeti.PlaneTree.degreeAt`, the number of children of a vertex (`0` off the vertices);
* `TauCeti.PlaneTree.graft`, which replaces the fringe subtree at a vertex by another tree;
* `TauCeti.PlaneTree.height` and `TauCeti.PlaneTree.generationSize`, the largest depth of a vertex
  and the number of vertices at a given depth.

The main results are that the vertex set satisfies the three conditions of Neveu: the root is a
vertex, the vertices are closed under prefixes, and `u ++ [j]` is a vertex exactly when
`1 ≤ j ≤ t.degreeAt u` (`TauCeti.PlaneTree.append_singleton_mem_vertices_iff`); that `vertices`
lists `t.size` addresses in strictly increasing lexicographic order, so that a vertex with a child
is followed in depth-first order by its first child (`TauCeti.PlaneTree.getD_vertices_add_one_eq`);
the identity `∑_{v ∈ t} k_v(t) + 1 = |t|` between degrees and size, with its forest form; the
recursions of the generation sizes and the height over the children of the root; the behaviour of
fringe subtrees and grafting under concatenation of addresses and on sizes; and the vertices of a
graft (`TauCeti.PlaneTree.mem_vertices_graft_iff`, `TauCeti.PlaneTree.vertices_graft_perm`).

Labels play no role in addresses, degrees, heights or generation sizes, so all definitions are
made for arbitrary labels; unlabelled plane trees are the case `α = Unit`. These are the finite
trees underlying the coding of trees by their depth-first data and the Bienaymé–Galton–Watson
tree.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), §2.
* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1.
* R. Abraham and J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  §2.1 and §3.1.2 (grafting).
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), (2.2).
-/

public section

namespace TauCeti

variable {α : Type*}

mutual
/-- The Ulam–Harris addresses of the vertices of a plane tree, in depth-first order: the root is
`[]`, and the `j`-th child of the vertex `u` is `u ++ [j]`, numbering children from `1`. -/
def PlaneTree.vertices : PlaneTree α → List (List ℕ)
  | .node _ ts => [] :: PlaneForest.verticesFrom ts 1
/-- The Ulam–Harris addresses of the vertices of a forest whose trees are numbered `i, i + 1, …`:
the root of the tree numbered `k` has the address `[k]`. -/
def PlaneForest.verticesFrom : PlaneForest α → ℕ → List (List ℕ)
  | [], _ => []
  | t :: ts, i => t.vertices.map (i :: ·) ++ PlaneForest.verticesFrom ts (i + 1)
end

namespace PlaneForest

@[simp] theorem verticesFrom_nil (i : ℕ) : verticesFrom ([] : PlaneForest α) i = [] := by
  rw [verticesFrom]

@[simp] theorem verticesFrom_cons (t : PlaneTree α) (ts : PlaneForest α) (i : ℕ) :
    verticesFrom (t :: ts) i = t.vertices.map (i :: ·) ++ verticesFrom ts (i + 1) := by
  rw [verticesFrom]

/-- The addresses of a concatenation of two forests are those of the first forest, followed by those
of the second one with its numbering continued. -/
@[simp] theorem verticesFrom_append (ts ts' : PlaneForest α) (i : ℕ) :
    verticesFrom (ts ++ ts') i = verticesFrom ts i ++ verticesFrom ts' (i + ts.length) := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih => simp [ih, Nat.add_assoc, Nat.add_comm 1]

/-- The addresses of a forest numbered from `i` are the words `(i + k) :: v` with `v` an address
of the tree at position `k`. -/
theorem mem_verticesFrom {ts : PlaneForest α} {i : ℕ} {u : List ℕ} :
    u ∈ verticesFrom ts i ↔ ∃ k, ∃ t ∈ ts[k]?, ∃ v ∈ t.vertices, u = (i + k) :: v := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih =>
    simp only [verticesFrom_cons, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨k, s, hs, v, hv, rfl⟩)
      · exact ⟨0, t, by simp, v, hv, by simp⟩
      · exact ⟨k + 1, s, by simpa using hs, v, hv, by grind⟩
    · rintro ⟨k, s, hs, v, hv, rfl⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hs
        exact .inl ⟨v, hs ▸ hv, by simp⟩
      | succ k => exact .inr ⟨k, s, by simpa using hs, v, hv, by grind⟩

/-- An address in a forest numbered from `i` is a nonempty word whose first letter is at least
`i`. -/
theorem exists_eq_cons_of_mem_verticesFrom {ts : PlaneForest α} {i : ℕ} {u : List ℕ}
    (hu : u ∈ verticesFrom ts i) : ∃ k v, i ≤ k ∧ u = k :: v := by
  obtain ⟨k, -, -, v, -, rfl⟩ := mem_verticesFrom.1 hu
  exact ⟨i + k, v, Nat.le_add_right i k, rfl⟩

/-- Dropping the first letter of each address of a forest gives the addresses of its trees,
one tree after another. -/
theorem map_tail_verticesFrom (ts : PlaneForest α) (i : ℕ) :
    (verticesFrom ts i).map List.tail = ts.flatMap PlaneTree.vertices := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih => simp [ih, Function.comp_def]

end PlaneForest

namespace PlaneTree

/-! ### Vertices -/

@[simp] theorem vertices_node (a : α) (ts : PlaneForest α) :
    (node a ts).vertices = [] :: PlaneForest.verticesFrom ts 1 := by
  rw [vertices]

/-- A leaf has only the root as a vertex. -/
@[simp] theorem vertices_leaf (a : α) : (leaf a).vertices = [[]] := by
  simp [leaf_def]

/-- The root `[]` is a vertex. -/
@[simp] theorem nil_mem_vertices (t : PlaneTree α) : [] ∈ t.vertices := by
  cases t
  simp

/-- Children are numbered from `1`, so no address contains the letter `0` in first position. -/
@[simp] theorem zero_cons_notMem_vertices (t : PlaneTree α) (u : List ℕ) :
    0 :: u ∉ t.vertices := by
  cases t
  simp only [vertices_node, List.mem_cons, reduceCtorEq, false_or, PlaneForest.mem_verticesFrom,
    List.cons.injEq, not_exists, not_and]
  omega

/-- `(j + 1) :: u` is a vertex of `node a ts` exactly when `u` is a vertex of the `j`-th child
`ts[j]`, counting from `0`. -/
theorem succ_cons_mem_vertices_node {a : α} {ts : PlaneForest α} {j : ℕ} {u : List ℕ} :
    (j + 1) :: u ∈ (node a ts).vertices ↔ ∃ t ∈ ts[j]?, u ∈ t.vertices := by
  simp only [vertices_node, List.mem_cons, reduceCtorEq, false_or,
    PlaneForest.mem_verticesFrom, List.cons.injEq]
  constructor
  · rintro ⟨k, t, ht, v, hv, hj, rfl⟩
    obtain rfl : k = j := by omega
    exact ⟨t, ht, hv⟩
  · rintro ⟨t, ht, hu⟩
    exact ⟨j, t, ht, u, hu, by omega, rfl⟩

/-- The vertices of `node a (s :: ts)` whose address starts with `1` are those of its first
child `s`. -/
theorem one_cons_mem_vertices_node_cons {a : α} {s : PlaneTree α} {ts : PlaneForest α}
    {u : List ℕ} : 1 :: u ∈ (node a (s :: ts)).vertices ↔ u ∈ s.vertices := by
  simpa using succ_cons_mem_vertices_node (a := a) (ts := s :: ts) (j := 0) (u := u)

/-- Removing the first child of the root lowers by one the number of each other child: the vertices
of `node a (s :: ts)` whose address starts with `j + 2` are those of `node a ts` whose address
starts with `j + 1`. -/
theorem add_two_cons_mem_vertices_node_cons {a : α} {s : PlaneTree α} {ts : PlaneForest α}
    {j : ℕ} {u : List ℕ} :
    (j + 2) :: u ∈ (node a (s :: ts)).vertices ↔ (j + 1) :: u ∈ (node a ts).vertices := by
  simp only [succ_cons_mem_vertices_node, List.getElem?_cons_succ]

/-- The vertices of a star, a root with `n` children that are all leaves, are the root and the
addresses `[1], …, [n]`. -/
theorem mem_vertices_node_replicate_leaf {a b : α} {n : ℕ} {u : List ℕ} :
    u ∈ (node a (List.replicate n (leaf b))).vertices ↔ u = [] ∨ ∃ i < n, u = [i + 1] := by
  rcases u with _ | ⟨_ | j, u⟩
  · simp
  · exact iff_of_false (zero_cons_notMem_vertices _ _) (by simp)
  · rw [succ_cons_mem_vertices_node]
    simp [List.getElem?_replicate]

/-- A plane tree has `t.size` vertices. -/
theorem length_vertices (t : PlaneTree α) : t.vertices.length = t.size := by
  induction t with
  | step a ts ih =>
    have h := congrArg List.length (PlaneForest.map_tail_verticesFrom ts 1)
    rw [List.length_map] at h
    simp only [vertices_node, List.length_cons, h, List.length_flatMap, size_node]
    rw [List.map_congr_left fun t ht ↦ ih t ht, Nat.add_comm]

/-! ### Fringe subtrees -/

/-- The fringe subtree of `t` rooted at the address `u`: the subtree formed by `u` and its
descendants, or `none` when `u` is not a vertex of `t`. -/
def fringe? : PlaneTree α → List ℕ → Option (PlaneTree α)
  | t, [] => some t
  | node _ _, 0 :: _ => none
  | node _ ts, (j + 1) :: u => ts[j]?.bind fun s ↦ s.fringe? u

@[simp] theorem fringe?_nil (t : PlaneTree α) : t.fringe? [] = some t := by
  cases t
  rw [fringe?]

@[simp] theorem fringe?_zero_cons (t : PlaneTree α) (u : List ℕ) : t.fringe? (0 :: u) = none := by
  cases t
  rw [fringe?]

@[simp] theorem fringe?_node_succ_cons (a : α) (ts : PlaneForest α) (j : ℕ) (u : List ℕ) :
    (node a ts).fringe? ((j + 1) :: u) = ts[j]?.bind fun s ↦ s.fringe? u := by
  rw [fringe?]

/-- The fringe subtree at `u ++ v` is the fringe subtree at `v` of the fringe subtree at `u`. -/
theorem fringe?_append (t : PlaneTree α) (u v : List ℕ) :
    t.fringe? (u ++ v) = (t.fringe? u).bind fun s ↦ s.fringe? v := by
  induction u generalizing t with
  | nil => simp
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => simp
    | succ j => simp [ih, Option.bind_assoc]

/-- An address is a vertex exactly when it has a fringe subtree. -/
theorem mem_vertices_iff_isSome_fringe? {t : PlaneTree α} {u : List ℕ} :
    u ∈ t.vertices ↔ (t.fringe? u).isSome := by
  induction u generalizing t with
  | nil => simp
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => exact iff_of_false (zero_cons_notMem_vertices _ _) (by simp)
    | succ j =>
      rw [succ_cons_mem_vertices_node, fringe?_node_succ_cons]
      cases ts[j]? <;> simp [ih]

/-- An address with a fringe subtree is a vertex. -/
theorem mem_vertices_of_fringe?_eq_some {t s : PlaneTree α} {u : List ℕ}
    (h : t.fringe? u = some s) : u ∈ t.vertices := by
  simp [mem_vertices_iff_isSome_fringe?, h]

/-- An address has no fringe subtree exactly when it is not a vertex. -/
theorem fringe?_eq_none_iff {t : PlaneTree α} {u : List ℕ} :
    t.fringe? u = none ↔ u ∉ t.vertices := by
  simp [mem_vertices_iff_isSome_fringe?]

/-- The vertices are closed under prefixes. -/
theorem mem_vertices_of_append_mem {t : PlaneTree α} {u v : List ℕ}
    (h : u ++ v ∈ t.vertices) : u ∈ t.vertices := by
  rw [mem_vertices_iff_isSome_fringe?, fringe?_append] at h
  exact mem_vertices_iff_isSome_fringe?.2 (Option.isSome_of_isSome_bind h)

/-- The descendants of a vertex `u` are the addresses `u ++ v` for the vertices `v` of the fringe
subtree at `u`. -/
theorem append_mem_vertices_iff_of_fringe?_eq_some {t s : PlaneTree α} {u v : List ℕ}
    (h : t.fringe? u = some s) : u ++ v ∈ t.vertices ↔ v ∈ s.vertices := by
  simp [mem_vertices_iff_isSome_fringe?, fringe?_append, h]

/-- A prefix of a vertex is a vertex. -/
theorem take_mem_vertices {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) (k : ℕ) :
    u.take k ∈ t.vertices :=
  mem_vertices_of_append_mem (v := u.drop k) (by rwa [List.take_append_drop])

/-- The parent of a vertex is a vertex. -/
theorem dropLast_mem_vertices {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    u.dropLast ∈ t.vertices := by
  rw [List.dropLast_eq_take]
  exact take_mem_vertices hu _

/-- A fringe subtree has at most as many vertices as the whole tree. -/
theorem size_le_size_of_fringe?_eq_some {t s : PlaneTree α} {u : List ℕ}
    (h : t.fringe? u = some s) : s.size ≤ t.size := by
  induction u generalizing t with
  | nil =>
    simp only [fringe?_nil, Option.some.injEq] at h
    rw [h]
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => simp at h
    | succ j =>
      rw [fringe?_node_succ_cons, Option.bind_eq_some_iff] at h
      obtain ⟨t', ht', hs⟩ := h
      exact (ih hs).trans (size_lt_size_of_mem (List.mem_of_getElem? ht')).le

/-- Reading a function of the depth and the fringe subtree of `node a ts` at the addresses of the
forest `ts`, which are numbered from `1`, whose length satisfies `p` gives its values at the
addresses of the trees of `ts` whose length plus one satisfies `p`, with depths raised by one, one
tree after another. -/
theorem map_length_fringe?_filter_verticesFrom {β : Type*} (p : ℕ → Bool)
    (f : ℕ → Option (PlaneTree α) → β) (a : α) (ts : PlaneForest α) :
    (((PlaneForest.verticesFrom ts 1).filter fun u ↦ p u.length).map fun u ↦
      f u.length ((node a ts).fringe? u)) =
        ts.flatMap fun t ↦ (t.vertices.filter fun v ↦ p (v.length + 1)).map fun v ↦
          f (v.length + 1) (t.fringe? v) := by
  -- Generalize over the trees `ps` preceding `ts`, which shift the numbering of `ts`.
  suffices ∀ ps : PlaneForest α,
      (((PlaneForest.verticesFrom ts (ps.length + 1)).filter fun u ↦ p u.length).map fun u ↦
        f u.length ((node a (ps ++ ts)).fringe? u)) =
          ts.flatMap fun t ↦ (t.vertices.filter fun v ↦ p (v.length + 1)).map fun v ↦
            f (v.length + 1) (t.fringe? v) by
    simpa using this []
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro ps
    have hps : ps.length + 1 + 1 = (ps ++ [t]).length + 1 := by simp
    rw [PlaneForest.verticesFrom_cons, List.filter_append, List.map_append, List.filter_map,
      List.map_map, hps, show ps ++ t :: ts = (ps ++ [t]) ++ ts by simp, ih, List.flatMap_cons]
    simp [Function.comp_def]

/-- Reading the fringe subtrees of `node a ts` at the addresses of the forest `ts`, which are
numbered from `1`, whose length satisfies `p` gives the fringe subtrees of its trees at the
addresses whose length plus one satisfies `p`, one tree after another. -/
theorem map_fringe?_filter_verticesFrom (p : ℕ → Bool) (a : α) (ts : PlaneForest α) :
    ((PlaneForest.verticesFrom ts 1).filter fun u ↦ p u.length).map (node a ts).fringe? =
      ts.flatMap fun t ↦ (t.vertices.filter fun v ↦ p (v.length + 1)).map t.fringe? :=
  map_length_fringe?_filter_verticesFrom p (fun _ o ↦ o) a ts

/-- Reading the fringe subtrees of `node a ts` at the addresses of the forest `ts`, which are
numbered from `1`, gives the fringe subtrees of its trees, one tree after another. -/
theorem map_fringe?_verticesFrom (a : α) (ts : PlaneForest α) :
    (PlaneForest.verticesFrom ts 1).map (node a ts).fringe? =
      ts.flatMap fun t ↦ t.vertices.map t.fringe? := by
  simpa using map_fringe?_filter_verticesFrom (fun _ ↦ true) a ts

/-! ### Degrees -/

/-- The number of children of the vertex at the address `u`, and `0` when `u` is not a
vertex. -/
def degreeAt (t : PlaneTree α) (u : List ℕ) : ℕ :=
  ((t.fringe? u).map fun s ↦ s.children.length).getD 0

/-- The defining formula of `TauCeti.PlaneTree.degreeAt`. -/
theorem degreeAt_def (t : PlaneTree α) (u : List ℕ) :
    t.degreeAt u = ((t.fringe? u).map fun s ↦ s.children.length).getD 0 := (rfl)

/-- The degree of a vertex is the number of children of the root of its fringe subtree. -/
theorem degreeAt_eq_of_fringe?_eq_some {t s : PlaneTree α} {u : List ℕ}
    (h : t.fringe? u = some s) : t.degreeAt u = s.children.length := by
  simp [degreeAt, h]

/-- The degree vanishes off the vertices. -/
theorem degreeAt_eq_zero_of_notMem {t : PlaneTree α} {u : List ℕ} (h : u ∉ t.vertices) :
    t.degreeAt u = 0 := by
  simp [degreeAt, fringe?_eq_none_iff.2 h]

@[simp] theorem degreeAt_nil (t : PlaneTree α) : t.degreeAt [] = t.children.length := by
  simp [degreeAt]

@[simp] theorem degreeAt_zero_cons (t : PlaneTree α) (u : List ℕ) : t.degreeAt (0 :: u) = 0 := by
  simp [degreeAt]

@[simp] theorem degreeAt_node_succ_cons (a : α) (ts : PlaneForest α) (j : ℕ) (u : List ℕ) :
    (node a ts).degreeAt ((j + 1) :: u) = (ts[j]?.map fun s ↦ s.degreeAt u).getD 0 := by
  simp only [degreeAt, fringe?_node_succ_cons]
  cases ts[j]? <;> simp

/-- The children of a vertex `u` are the addresses `u ++ [j]` with `1 ≤ j ≤ t.degreeAt u`; when
`u` is not a vertex, both sides are false. -/
theorem append_singleton_mem_vertices_iff {t : PlaneTree α} {u : List ℕ} {j : ℕ} :
    u ++ [j] ∈ t.vertices ↔ 1 ≤ j ∧ j ≤ t.degreeAt u := by
  rw [mem_vertices_iff_isSome_fringe?, fringe?_append, degreeAt]
  rcases t.fringe? u with _ | ⟨b, cs⟩
  · simp
    omega
  · cases j with
    | zero => simp
    | succ j => simp [Nat.lt_iff_add_one_le]

/-- The degrees of `node a ts` at the vertices whose depth satisfies `p`, in depth-first order: the
number of children of the root when `p 0` holds, followed, for each child, by its degrees at the
vertices whose depth plus one satisfies `p`. -/
theorem map_degreeAt_filter_vertices_node (p : ℕ → Bool) (a : α) (ts : PlaneForest α) :
    ((node a ts).vertices.filter fun u ↦ p u.length).map (node a ts).degreeAt =
      (if p 0 then [ts.length] else []) ++
        ts.flatMap fun t ↦ (t.vertices.filter fun v ↦ p (v.length + 1)).map t.degreeAt := by
  have hd (t : PlaneTree α) :
      t.degreeAt = (fun o ↦ (o.map fun s ↦ s.children.length).getD 0) ∘ t.fringe? :=
    funext t.degreeAt_def
  have h := congrArg (List.map fun o : Option (PlaneTree α) ↦
    (o.map fun s ↦ s.children.length).getD 0) (map_fringe?_filter_verticesFrom p a ts)
  simp only [List.map_map, List.map_flatMap, ← hd] at h
  rw [vertices_node, List.filter_cons, List.length_nil, ← h]
  split <;> simp

/-- The depth-first list of degrees of `node a ts` is the number of children of the root,
followed by the depth-first lists of degrees of its children. -/
theorem map_degreeAt_vertices_node (a : α) (ts : PlaneForest α) :
    (node a ts).vertices.map (node a ts).degreeAt =
      ts.length :: ts.flatMap fun t ↦ t.vertices.map t.degreeAt := by
  simpa using map_degreeAt_filter_vertices_node (fun _ ↦ true) a ts

/-- Reading a function of the depth and the degree along the vertices of `node a ts`, in depth-first
order: its value at depth `0` and degree `ts.length` for the root, followed, for each child, by its
values at the vertices of the child, with depths raised by one. -/
theorem map_length_degreeAt_vertices_node {β : Type*} (f : ℕ → ℕ → β) (a : α)
    (ts : PlaneForest α) :
    ((node a ts).vertices.map fun u ↦ f u.length ((node a ts).degreeAt u)) =
      f 0 ts.length ::
        ts.flatMap fun t ↦ t.vertices.map fun u ↦ f (u.length + 1) (t.degreeAt u) := by
  simpa [degreeAt_def] using map_length_fringe?_filter_verticesFrom (fun _ ↦ true)
    (fun d o ↦ f d ((o.map fun s ↦ s.children.length).getD 0)) a ts

/-- The degrees determine an unlabelled plane tree: two trees with the same number of children
at every address are equal. -/
theorem degreeAt_injective : Function.Injective (degreeAt : PlaneTree Unit → List ℕ → ℕ) := by
  intro t s h
  induction t generalizing s with
  | step a ts ih =>
    obtain ⟨b, ss⟩ := s
    have hlen : ts.length = ss.length := by simpa using congrFun h []
    obtain rfl : a = b := Subsingleton.elim a b
    refine congrArg (node a) (List.ext_getElem hlen fun j hj hj' ↦ ?_)
    refine ih _ (List.getElem_mem hj) (funext fun v ↦ ?_)
    simpa [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] using
      congrFun h ((j + 1) :: v)

/-- The vertices determine an unlabelled plane tree: two trees with the same vertices are equal. -/
theorem eq_of_forall_mem_vertices_iff {t s : PlaneTree Unit}
    (h : ∀ v, v ∈ t.vertices ↔ v ∈ s.vertices) : t = s := by
  refine degreeAt_injective (funext fun v ↦ ?_)
  have key (j : ℕ) : 1 ≤ j ∧ j ≤ t.degreeAt v ↔ 1 ≤ j ∧ j ≤ s.degreeAt v := by
    rw [← append_singleton_mem_vertices_iff, ← append_singleton_mem_vertices_iff, h]
  have h₁ := key (t.degreeAt v)
  have h₂ := key (s.degreeAt v)
  omega

/-- The degree identity for a forest, from the degree identity for each of its trees. -/
private theorem sum_flatMap_degreeAt_add_length_of_forall {f : PlaneForest α}
    (h : ∀ t ∈ f, (t.vertices.map t.degreeAt).sum + 1 = t.size) :
    (f.flatMap fun t ↦ t.vertices.map t.degreeAt).sum + f.length = (f.map size).sum := by
  induction f with
  | nil => simp
  | cons t f ih =>
    have ht := h t (by simp)
    have hf := ih fun s hs ↦ h s (by simp [hs])
    simp only [List.flatMap_cons, List.sum_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The degrees of a plane tree add up to its number of vertices minus one:
`∑_{v ∈ t} k_v(t) + 1 = |t|`. -/
theorem sum_map_degreeAt_vertices_add_one (t : PlaneTree α) :
    (t.vertices.map t.degreeAt).sum + 1 = t.size := by
  induction t with
  | step a ts ih =>
    have := sum_flatMap_degreeAt_add_length_of_forall ih
    rw [map_degreeAt_vertices_node, List.sum_cons, size_node]
    omega

/-! ### Height and generation sizes -/

/-- The height of a plane tree: the largest depth of a vertex, counting edges, so that a leaf
has height `0`. -/
def height : PlaneTree α → ℕ
  | node _ ts => (ts.map fun t ↦ t.height + 1).foldr max 0

/-- The height of `node a ts` is the largest value of `height t + 1` over its children `t`,
and `0` when there are none. -/
@[simp] theorem height_node (a : α) (ts : PlaneForest α) :
    (node a ts).height = (ts.map fun t ↦ t.height + 1).foldr max 0 := by
  rw [height]

@[simp] theorem height_leaf (a : α) : (leaf a).height = 0 := by
  simp [leaf_def]

/-- The height of a tree with at least one child is one more than the largest height of its
children. -/
theorem height_node_of_ne_nil (a : α) {ts : PlaneForest α} (h : ts ≠ []) :
    (node a ts).height = 1 + (ts.map height).foldr max 0 := by
  rw [height_node]
  clear a
  induction ts with
  | nil => exact absurd rfl h
  | cons t ts ih =>
    rcases eq_or_ne ts [] with rfl | hts
    · simp [Nat.add_comm]
    · simp only [List.map_cons, List.foldr_cons, ih hts]
      omega

/-- Every vertex has depth at most the height. -/
theorem length_le_height {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    u.length ≤ t.height := by
  induction t generalizing u with
  | step a ts ih =>
    rcases u with _ | ⟨_ | j, u⟩
    · simp
    · exact absurd hu (zero_cons_notMem_vertices _ _)
    · rw [succ_cons_mem_vertices_node] at hu
      obtain ⟨t, ht, hu⟩ := hu
      have htm := List.mem_of_getElem? ht
      rw [height_node, List.length_cons]
      exact List.le_max_of_le' 0 (List.mem_map_of_mem (f := fun t ↦ t.height + 1) htm)
        (by simpa using ih t htm hu)

/-- Some vertex has depth equal to the height. -/
theorem exists_mem_vertices_length_eq_height (t : PlaneTree α) :
    ∃ u ∈ t.vertices, u.length = t.height := by
  induction t with
  | step a ts ih =>
    rcases eq_or_ne ts [] with rfl | hts
    · exact ⟨[], by simp, by simp⟩
    · have hne : ts.map (fun t ↦ t.height + 1) ≠ [] := by simpa using hts
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (List.maximum_ne_bot_of_ne_nil hne)
      obtain ⟨t, htm, rfl⟩ := List.mem_map.1 (List.maximum_mem hm)
      have hmax : (ts.map fun t ↦ t.height + 1).foldr max 0 = t.height + 1 := by
        rw [← Nat.bot_eq_zero]
        exact WithBot.coe_injective ((List.foldr_max_of_ne_nil hne).trans hm)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 htm
      obtain ⟨u, hu, hlen⟩ := ih t htm
      refine ⟨(j + 1) :: u, succ_cons_mem_vertices_node.2 ⟨t, hj, hu⟩, ?_⟩
      rw [height_node, hmax, List.length_cons, hlen]

/-- An address at depth at least the height has no children. -/
theorem degreeAt_eq_zero_of_height_le_length {t : PlaneTree α} {u : List ℕ}
    (h : t.height ≤ u.length) : t.degreeAt u = 0 := by
  by_contra hne
  have := length_le_height
    (append_singleton_mem_vertices_iff.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hne⟩)
  simp only [List.length_append, List.length_singleton] at this
  omega

/-- The number of vertices at depth `h`. -/
def generationSize (t : PlaneTree α) (h : ℕ) : ℕ := t.vertices.countP (·.length = h)

/-- Unfolding `TauCeti.PlaneTree.generationSize`. -/
theorem generationSize_eq_countP (t : PlaneTree α) (h : ℕ) :
    t.generationSize h = t.vertices.countP (·.length = h) := by
  rw [generationSize]

/-- The root is the only vertex at depth `0`. -/
@[simp] theorem generationSize_zero (t : PlaneTree α) : t.generationSize 0 = 1 := by
  obtain ⟨a, ts⟩ := t
  rw [generationSize, vertices_node, List.countP_cons, List.countP_eq_zero.2]
  · simp
  · intro u hu
    obtain ⟨k, -, -, v, -, rfl⟩ := PlaneForest.mem_verticesFrom.1 hu
    simp

end PlaneTree

/-- Prefixing a vertex address with the number of its tree raises its depth by one, so the
addresses of depth `h + 1` of a forest are those of depth `h` of its trees. -/
theorem PlaneForest.countP_length_verticesFrom (ts : PlaneForest α) (i h : ℕ) :
    (PlaneForest.verticesFrom ts i).countP (·.length = h + 1) =
      (ts.map fun t ↦ t.generationSize h).sum := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih => simp [List.countP_map, Function.comp_def, ih, PlaneTree.generationSize]

namespace PlaneTree

/-- The vertices at depth `h + 1` of `node a ts` are those at depth `h` of its children. -/
@[simp] theorem generationSize_node_succ (a : α) (ts : PlaneForest α) (h : ℕ) :
    (node a ts).generationSize (h + 1) = (ts.map fun t ↦ t.generationSize h).sum := by
  rw [generationSize, vertices_node]
  simp [PlaneForest.countP_length_verticesFrom]

/-- A generation is empty exactly when it lies beyond the height. -/
@[simp] theorem generationSize_eq_zero_iff {t : PlaneTree α} {h : ℕ} :
    t.generationSize h = 0 ↔ t.height < h := by
  simp only [generationSize, List.countP_eq_zero, decide_eq_true_eq]
  refine ⟨fun h0 ↦ ?_, fun hh u hu ↦ ((length_le_height hu).trans_lt hh).ne⟩
  by_contra! hh
  -- A vertex of maximal depth has an ancestor at depth `h`.
  obtain ⟨u, hu, hlen⟩ := exists_mem_vertices_length_eq_height t
  exact h0 _ (take_mem_vertices hu h) (by simp [hlen, hh])

/-- The first `n` generation sizes add up to the number of vertices of depth less than `n`. -/
theorem sum_range_generationSize_eq_countP (t : PlaneTree α) (n : ℕ) :
    ∑ h ∈ Finset.range n, t.generationSize h = t.vertices.countP (·.length < n) := by
  simp only [generationSize]
  induction t.vertices with
  | nil => simp
  | cons u L ih => simp [List.countP_cons, Finset.sum_add_distrib, Finset.sum_ite_eq, ih]

/-- The generation sizes add up to the number of vertices. -/
theorem sum_range_generationSize (t : PlaneTree α) :
    ∑ h ∈ Finset.range (t.height + 1), t.generationSize h = t.size := by
  rw [sum_range_generationSize_eq_countP, ← length_vertices]
  exact List.countP_eq_length.2 fun u hu ↦ by simpa [Nat.lt_succ_iff] using length_le_height hu

/-- A plane tree has height `0` exactly when the root is its only vertex. -/
theorem height_eq_zero_iff {t : PlaneTree α} : t.height = 0 ↔ t.size = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using t.sum_range_generationSize.symm
  · obtain ⟨a, _ | ⟨s, ts⟩⟩ := t
    · simp
    · simp [s.size_pos.ne'] at h

/-! ### Depth-first order -/

/-- The vertices are listed in strictly increasing lexicographic order. -/
theorem pairwise_lt_vertices (t : PlaneTree α) : t.vertices.Pairwise (· < ·) := by
  induction t with
  | step a ts ih =>
    rw [vertices_node, List.pairwise_cons]
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · obtain ⟨k, v, -, rfl⟩ := PlaneForest.exists_eq_cons_of_mem_verticesFrom hu
      exact List.nil_lt_cons _ _
    · suffices ∀ i, (PlaneForest.verticesFrom ts i).Pairwise (· < ·) from this 1
      clear a
      induction ts with
      | nil => simp
      | cons t ts ih' =>
        intro i
        rw [PlaneForest.verticesFrom_cons, List.pairwise_append, List.pairwise_map]
        refine ⟨(ih t (by simp)).imp fun h ↦ List.cons_lt_cons_iff.2 (.inr ⟨rfl, h⟩),
          ih' (fun s hs ↦ ih s (by simp [hs])) _, ?_⟩
        intro u hu w hw
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
        obtain ⟨k, x, hk, rfl⟩ := PlaneForest.exists_eq_cons_of_mem_verticesFrom hw
        exact List.cons_lt_cons_of_lt hk

/-- No address is listed twice. -/
theorem nodup_vertices (t : PlaneTree α) : t.vertices.Nodup :=
  t.pairwise_lt_vertices.imp ne_of_lt

/-- A plane tree has as many addresses as vertices. -/
@[simp] theorem card_toFinset_vertices (t : PlaneTree α) : t.vertices.toFinset.card = t.size := by
  rw [List.toFinset_card_of_nodup t.nodup_vertices, length_vertices]

/-- The vertex `0` in depth-first order is the root. -/
theorem getD_vertices_zero (t : PlaneTree α) : t.vertices.getD 0 [] = [] := by
  cases t
  simp

/-- The vertex numbered `k` in depth-first order is a vertex; for `k ≥ t.size` it is the default
value `[]`, the root. -/
theorem getD_vertices_mem (t : PlaneTree α) (k : ℕ) : t.vertices.getD k [] ∈ t.vertices := by
  rcases lt_or_ge k t.vertices.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ hk]
    exact t.nil_mem_vertices

/-- Every vertex is numbered by some `k < t.size` in depth-first order. -/
theorem exists_getD_vertices_eq {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    ∃ k < t.size, t.vertices.getD k [] = u := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
  exact ⟨k, t.length_vertices ▸ hk, List.getD_eq_getElem _ _ hk⟩

/-- Numbering the vertices in depth-first order is strictly monotone. -/
theorem getD_vertices_lt_getD_vertices_iff {t : PlaneTree α} {k l : ℕ} (hk : k < t.size)
    (hl : l < t.size) : t.vertices.getD k [] < t.vertices.getD l [] ↔ k < l := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_vertices]),
    List.getD_eq_getElem _ _ (by rwa [length_vertices]),
    t.pairwise_lt_vertices.sortedLT.getElem_lt_getElem_iff]

/-- Numbering the vertices in depth-first order is monotone. -/
theorem getD_vertices_le_getD_vertices_iff {t : PlaneTree α} {k l : ℕ} (hk : k < t.size)
    (hl : l < t.size) : t.vertices.getD k [] ≤ t.vertices.getD l [] ↔ k ≤ l := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_vertices]),
    List.getD_eq_getElem _ _ (by rwa [length_vertices]),
    t.pairwise_lt_vertices.sortedLT.getElem_le_getElem_iff]

/-- Numbering the vertices in depth-first order is injective. -/
theorem getD_vertices_inj {t : PlaneTree α} {k l : ℕ} (hk : k < t.size) (hl : l < t.size) :
    t.vertices.getD k [] = t.vertices.getD l [] ↔ k = l := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_vertices]),
    List.getD_eq_getElem _ _ (by rwa [length_vertices]), t.nodup_vertices.getElem_inj_iff]

/-- No vertex lies strictly between a vertex `u` and its first child `u ++ [1]`. -/
theorem append_one_le_of_lt {t : PlaneTree α} {u x : List ℕ} (hx : x ∈ t.vertices) (h : u < x) :
    u ++ [1] ≤ x := by
  by_contra hlt
  obtain ⟨m, hm, z, rfl⟩ := List.lt_and_lt_append_singleton_iff.1 ⟨h, not_le.1 hlt⟩
  obtain rfl : m = 0 := by omega
  simpa using append_singleton_mem_vertices_iff.1 (mem_vertices_of_append_mem hx)

/-- If the vertex numbered `k` in depth-first order has a child, its first child is the vertex
numbered `k + 1`. -/
theorem getD_vertices_add_one_eq {t : PlaneTree α} {k : ℕ} (hk : k < t.size)
    (h : t.vertices.getD k [] ++ [1] ∈ t.vertices) :
    k + 1 < t.size ∧ t.vertices.getD (k + 1) [] = t.vertices.getD k [] ++ [1] := by
  obtain ⟨l, hl, hle⟩ := exists_getD_vertices_eq h
  have hkl : k < l := (getD_vertices_lt_getD_vertices_iff hk hl).1
    (hle ▸ List.lt_append_of_ne_nil _ (List.cons_ne_nil 1 []))
  have h₁ := append_one_le_of_lt (t.getD_vertices_mem (k + 1))
    ((getD_vertices_lt_getD_vertices_iff hk (by omega)).2 (Nat.lt_add_one k))
  have h₂ := (getD_vertices_le_getD_vertices_iff (k := k + 1) (by omega) hl).2 hkl
  exact ⟨by omega, le_antisymm (hle ▸ h₂) h₁⟩

/-! ### Grafting -/

/-- `t.graft u s` replaces the fringe subtree of `t` at the vertex `u` by `s`; it is `t` when
`u` is not a vertex. At a leaf `u` this is the grafting `t ⊛_u s` of Abraham–Delmas. -/
def graft : PlaneTree α → List ℕ → PlaneTree α → PlaneTree α
  | _, [], s => s
  | node a ts, 0 :: _, _ => node a ts
  | node a ts, (j + 1) :: u, s => node a (ts.modify j fun t ↦ t.graft u s)

@[simp] theorem graft_nil (t s : PlaneTree α) : t.graft [] s = s := by
  cases t
  rw [graft]

@[simp] theorem graft_zero_cons (t s : PlaneTree α) (u : List ℕ) : t.graft (0 :: u) s = t := by
  cases t
  rw [graft]

@[simp] theorem graft_node_succ_cons (a : α) (ts : PlaneForest α) (j : ℕ) (u : List ℕ)
    (s : PlaneTree α) :
    (node a ts).graft ((j + 1) :: u) s = node a (ts.modify j fun t ↦ t.graft u s) := by
  rw [graft]

/-- After grafting `s` at a vertex `u`, the fringe subtree at `u` is `s`. -/
theorem fringe?_graft_self {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices)
    (s : PlaneTree α) : (t.graft u s).fringe? u = some s := by
  induction u generalizing t with
  | nil => simp
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => exact absurd hu (zero_cons_notMem_vertices _ _)
    | succ j =>
      obtain ⟨t', ht', hu'⟩ := succ_cons_mem_vertices_node.1 hu
      rw [Option.mem_def] at ht'
      simp [ht', ih hu']

/-- Grafting at `u` the fringe subtree that is already there changes nothing. -/
theorem graft_eq_self_of_fringe?_eq_some {t s : PlaneTree α} {u : List ℕ}
    (h : t.fringe? u = some s) : t.graft u s = t := by
  induction u generalizing t with
  | nil => simpa using h.symm
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => simp at h
    | succ j =>
      rw [fringe?_node_succ_cons, Option.bind_eq_some_iff] at h
      obtain ⟨t', ht', hs⟩ := h
      rw [graft_node_succ_cons, List.modify_eq_self_of_getElem? fun x hx ↦ ?_]
      rw [hx, Option.some.injEq] at ht'
      exact ht' ▸ ih hs

/-- Grafting at an address that is not a vertex changes nothing. -/
theorem graft_eq_self_of_notMem {t : PlaneTree α} {u : List ℕ} (h : u ∉ t.vertices)
    (s : PlaneTree α) : t.graft u s = t := by
  induction u generalizing t with
  | nil => simp at h
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => simp
    | succ j =>
      rw [graft_node_succ_cons, List.modify_eq_self_of_getElem? fun t' ht ↦
        ih fun hu ↦ h (succ_cons_mem_vertices_node.2 ⟨t', ht, hu⟩)]

/-- At an address that is not a vertex of `t`, the only graft of `t` is `t` itself. -/
theorem range_graft_of_notMem {t : PlaneTree α} {u : List ℕ} (h : u ∉ t.vertices) :
    Set.range (t.graft u) = {t} :=
  have : Nonempty (PlaneTree α) := ⟨t⟩
  Set.range_eq_singleton (graft_eq_self_of_notMem h)

/-- After grafting `s` at a vertex `u`, the degrees at the addresses extending `u` are those of `s`,
and the degrees at the other addresses are unchanged. -/
theorem degreeAt_graft {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) (s : PlaneTree α)
    (v : List ℕ) :
    (t.graft u s).degreeAt v =
      if u <+: v then s.degreeAt (v.drop u.length) else t.degreeAt v := by
  induction u generalizing t v with
  | nil => simp
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => exact absurd hu (zero_cons_notMem_vertices _ _)
    | succ j =>
      obtain ⟨t', ht', hu'⟩ := succ_cons_mem_vertices_node.1 hu
      rw [Option.mem_def] at ht'
      rcases v with _ | ⟨_ | i, v⟩
      · simp
      · simp
      · rw [graft_node_succ_cons, degreeAt_node_succ_cons, degreeAt_node_succ_cons,
          List.getElem?_modify]
        by_cases hij : j = i
        · subst hij
          simp [ht', ih hu']
        · simp [hij]

/-- After grafting `s` at a vertex `u`, the vertices extending `u` are the addresses `u ++ v` for
the vertices `v` of `s`, and the other vertices are unchanged. -/
theorem mem_vertices_graft_iff {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices)
    (s : PlaneTree α) {v : List ℕ} :
    v ∈ (t.graft u s).vertices ↔
      if u <+: v then v.drop u.length ∈ s.vertices else v ∈ t.vertices := by
  induction u generalizing t v with
  | nil => simp
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => exact absurd hu (zero_cons_notMem_vertices _ _)
    | succ j =>
      obtain ⟨t', ht', hu'⟩ := succ_cons_mem_vertices_node.1 hu
      rw [Option.mem_def] at ht'
      rcases v with _ | ⟨_ | i, v⟩
      · simp
      · rw [ite_eq_right (by simp)]
        exact iff_of_false (zero_cons_notMem_vertices _ v) (zero_cons_notMem_vertices _ v)
      · rw [graft_node_succ_cons, succ_cons_mem_vertices_node, succ_cons_mem_vertices_node,
          List.getElem?_modify]
        by_cases hij : j = i
        · subst hij
          simp [ht', ih hu']
        · simp [hij]

/-- Grafting `s` at a vertex `u` keeps the vertices that do not extend `u` and adds the addresses
`u ++ v` for the vertices `v` of `s`. The equality is up to order: in the depth-first list of the
graft the new vertices form a block. -/
theorem vertices_graft_perm {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices)
    (s : PlaneTree α) :
    (t.graft u s).vertices.Perm
      (t.vertices.filter (fun v ↦ ¬u <+: v) ++ s.vertices.map (u ++ ·)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_vertices _) (List.nodup_append'.2
    ⟨t.nodup_vertices.filter _, s.nodup_vertices.map (List.append_right_injective u), ?_⟩)).2
      fun v ↦ ?_
  · simp only [List.disjoint_left, List.mem_filter, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨-, hv⟩ ⟨w, -, rfl⟩
    exact hv (List.prefix_append u w)
  · rw [mem_vertices_graft_iff hu, List.mem_append, List.mem_filter, List.mem_map]
    by_cases huv : u <+: v
    · obtain ⟨w, rfl⟩ := huv
      simp
    · have hne (w : List ℕ) : u ++ w ≠ v := fun h ↦ huv ⟨w, h⟩
      simp [huv, hne]

/-- Different trees give different grafts at a vertex. -/
theorem graft_injective {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    Function.Injective (t.graft u) := fun s s' h ↦ by
  simpa [fringe?_graft_self hu] using congrArg (fringe? · u) h

/-- Grafting `s` in place of the fringe subtree `r` at `u` changes the number of vertices by
`|s| - |r|`. -/
theorem size_graft_add_size {t r : PlaneTree α} {u : List ℕ} (h : t.fringe? u = some r)
    (s : PlaneTree α) : (t.graft u s).size + r.size = t.size + s.size := by
  induction u generalizing t with
  | nil =>
    simp only [fringe?_nil, Option.some.injEq] at h
    simp [h, Nat.add_comm]
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => simp at h
    | succ j =>
      rw [fringe?_node_succ_cons, Option.bind_eq_some_iff] at h
      obtain ⟨t', ht', hr⟩ := h
      have key := ih hr
      have hsum := List.sum_map_modify_add ht' (fun t ↦ t.graft u s) size
      simp only [graft_node_succ_cons, size_node]
      omega

/-- Grafting `s` at a leaf `u` of `t` gives a tree with `|t| + |s| - 1` vertices. -/
theorem size_graft_add_one {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices)
    (h0 : t.degreeAt u = 0) (s : PlaneTree α) : (t.graft u s).size + 1 = t.size + s.size := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mem_vertices_iff_isSome_fringe?.1 hu)
  rw [degreeAt_eq_of_fringe?_eq_some hr, List.length_eq_zero_iff] at h0
  obtain ⟨b, cs⟩ := r
  simp only [children_node] at h0
  subst h0
  simpa using size_graft_add_size hr s

end PlaneTree

/-- The vertices of a plane tree, as Ulam–Harris addresses. -/
abbrev TreeVertex (t : PlaneTree α) : Type :=
  {u : List ℕ // u ∈ t.vertices}

/-- The root `[]`, as a vertex. -/
instance (t : PlaneTree α) : Inhabited (TreeVertex t) :=
  ⟨⟨[], t.nil_mem_vertices⟩⟩

/-- The address of the root is `[]`. -/
@[simp] theorem TreeVertex.val_default (t : PlaneTree α) :
    (default : TreeVertex t).val = [] := rfl

/-- The root is the only vertex with address `[]`. -/
@[simp]
theorem TreeVertex.val_eq_nil_iff {t : PlaneTree α} {u : TreeVertex t} :
    u.val = [] ↔ u = default := by
  rw [Subtype.ext_iff, val_default]

/-- A plane tree has `t.size` vertices. -/
@[simp]
theorem card_treeVertex (t : PlaneTree α) : Fintype.card (TreeVertex t) = t.size := by
  rw [← t.length_vertices, ← List.toFinset_card_of_nodup t.nodup_vertices]
  exact Fintype.card_of_subtype _ fun _ ↦ List.mem_toFinset

/-- A product over the vertices of a plane tree, as a product along the list of its vertices. -/
@[to_additive /-- A sum over the vertices of a plane tree, as a sum along the list of its
vertices. -/]
theorem prod_treeVertex {M : Type*} [CommMonoid M] (t : PlaneTree α) (g : List ℕ → M) :
    ∏ u : TreeVertex t, g u.val = (t.vertices.map g).prod := by
  rw [← List.prod_toFinset g t.nodup_vertices]
  exact (Finset.prod_subtype _ (fun _ ↦ List.mem_toFinset) g).symm

namespace PlaneForest

/-- The forest form of the degree identity: in a forest of `r` trees with `n` vertices, the
degrees, listed tree after tree, add up to `n - r`. -/
theorem sum_flatMap_degreeAt_add_length (f : PlaneForest α) :
    (f.flatMap fun t ↦ t.vertices.map t.degreeAt).sum + f.length = f.size := by
  rw [size_def]
  exact PlaneTree.sum_flatMap_degreeAt_add_length_of_forall fun t _ ↦
    t.sum_map_degreeAt_vertices_add_one

end PlaneForest

/-! ### Checks

The unlabelled tree `node () [node () [leaf ()], leaf ()]`, written out with
`leaf () = node () []`: its root has two children, the first of which has one child. -/

section Checks

open PlaneTree

example : (node () [node () [node () []], node () []]).vertices = [[], [1], [1, 1], [2]] := by
  decide

example : (node () [node () [node () []], node () []]).size = 4 := by
  simp

example : (node () [node () [node () []], node () []]).height = 2 := by
  simp

example : (node () [node () [node () []], node () []]).degreeAt [] = 2 ∧
    (node () [node () [node () []], node () []]).degreeAt [1] = 1 ∧
    (node () [node () [node () []], node () []]).degreeAt [3] = 0 := by
  simp

example :
    (List.range 3).map (node () [node () [node () []], node () []]).generationSize = [1, 2, 1] := by
  decide

example : (node () [node () [node () []], node () []]).fringe? [3] = none := by
  simp

end Checks

end TauCeti
