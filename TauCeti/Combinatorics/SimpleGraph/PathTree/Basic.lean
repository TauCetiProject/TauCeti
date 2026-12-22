/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Godsil's path tree

The vertices of `SimpleGraph.pathTree G u` are the paths of `G` starting at `u`, with their
endpoints retained. Two vertices are adjacent when one path extends the other by one edge.
The zero-length path is the root. The resulting graph is a tree, even when `G` is infinite
or disconnected. For finite `G` it is finite, and its degrees are bounded by the degrees at
the corresponding endpoints in `G`.

Path trees turn identities for the matching polynomial of a general graph into identities
for trees, where adjacency characteristic polynomials can be used instead.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §2.
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), §26.5.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (u : V)

/-- Godsil's path tree rooted at `u`: vertices are paths starting at `u`, and an edge
adds or removes the last edge of a path. -/
def pathTree : SimpleGraph (Σ v, G.Path u v) :=
  .fromRel fun p q ↦ ∃ h : G.Adj p.1 q.1, p.2.val.concat h = q.2.val

/-- The root of the path tree, represented by the zero-length path. -/
def pathTreeRoot : Σ v, G.Path u v := ⟨u, Path.nil⟩

/-- The root is the vertex represented by the zero-length path at `u`. -/
theorem pathTreeRoot_def : G.pathTreeRoot u = ⟨u, Path.nil⟩ := (rfl)

variable {G u}

/-- Adjacency in the path tree is extension by one edge, in either direction. -/
@[simp]
theorem pathTree_adj {p q : Σ v, G.Path u v} :
    (G.pathTree u).Adj p q ↔
      (∃ h : G.Adj p.1 q.1, p.2.val.concat h = q.2.val) ∨
      (∃ h : G.Adj q.1 p.1, q.2.val.concat h = p.2.val) := by
  rw [pathTree, fromRel_adj]
  refine and_iff_right_of_imp fun h ↦ ?_
  rintro rfl
  rcases h with ⟨h, he⟩ | ⟨h, he⟩ <;>
    have := congrArg Walk.length he <;> simp at this

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.pathTree u).Adj :=
  fun _ _ ↦ decidable_of_iff' _ pathTree_adj

/-- Adjacent vertices in the path tree have adjacent endpoints in the original graph. -/
theorem pathTree_adj_end {p q : Σ v, G.Path u v} (h : (G.pathTree u).Adj p q) :
    G.Adj p.1 q.1 := by
  rcases pathTree_adj.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact h.symm

/-- Along an edge of the path tree, the path lengths differ by exactly one. -/
theorem pathTree_adj_length {p q : Σ v, G.Path u v} (h : (G.pathTree u).Adj p q) :
    p.2.val.length + 1 = q.2.val.length ∨ q.2.val.length + 1 = p.2.val.length := by
  rcases pathTree_adj.1 h with ⟨h, he⟩ | ⟨h, he⟩
  · exact Or.inl (by simpa using congrArg Walk.length he)
  · exact Or.inr (by simpa using congrArg Walk.length he)

/-- A path has at most one predecessor obtained by removing its last edge. -/
theorem pathTree_eq_of_adj_of_length_le {p q r : Σ v, G.Path u v}
    (hq : (G.pathTree u).Adj p q) (hr : (G.pathTree u).Adj p r)
    (hlq : q.2.val.length ≤ p.2.val.length) (hlr : r.2.val.length ≤ p.2.val.length) :
    q = r := by
  have predecessor {q : Σ v, G.Path u v} (hq : (G.pathTree u).Adj p q)
      (hlq : q.2.val.length ≤ p.2.val.length) :
      ∃ h : G.Adj q.1 p.1, q.2.val.concat h = p.2.val := by
    rcases pathTree_adj.1 hq with ⟨h, he⟩ | h
    · have := congrArg Walk.length he
      simp only [Walk.length_concat] at this
      omega
    · exact h
  obtain ⟨h, he⟩ := predecessor hq hlq
  obtain ⟨k, hk⟩ := predecessor hr hlr
  exact Path.sigma_eq_of_concat_eq q.2 r.2 (he.trans hk.symm)

/-- Every path-tree vertex can be reached from the root by its successive prefixes. -/
theorem pathTree_reachable_root (G : SimpleGraph V) (u : V) (p : Σ v, G.Path u v) :
    (G.pathTree u).Reachable (G.pathTreeRoot u) p := by
  obtain ⟨v, p, hp⟩ := p
  induction p using Walk.concatRec with
  | Hnil => exact .rfl
  | @Hconcat a b c p h ih =>
    have hp' := (Walk.isPath_concat h).1 hp
    exact (ih hp'.1).trans ((pathTree_adj.2 (Or.inl ⟨h, rfl⟩)).reachable)

/-- Godsil's path tree is a tree, without any finiteness or connectedness assumption on `G`. -/
theorem pathTree_isTree (G : SimpleGraph V) (u : V) : (G.pathTree u).IsTree := by
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨G.pathTreeRoot u, ?_⟩, ?_⟩
  · exact G.pathTree_reachable_root u
  · exact isAcyclic_of_forall_adj_le_eq (fun p ↦ p.2.val.length)
      (by
        intro p q r hq hr hlq hlr
        exact pathTree_eq_of_adj_of_length_le hq hr hlq hlr)

/-- The root has endpoint `u`. -/
@[simp]
theorem pathTreeRoot_fst (G : SimpleGraph V) (u : V) : (G.pathTreeRoot u).1 = u := (rfl)

/-- The root has path length zero. -/
@[simp]
theorem length_pathTreeRoot (G : SimpleGraph V) (u : V) :
    (G.pathTreeRoot u).2.val.length = 0 := (rfl)

/-- The second vertex of the root, a path of length zero, is `u` itself. -/
@[simp]
theorem snd_pathTreeRoot (G : SimpleGraph V) (u : V) : (G.pathTreeRoot u).2.val.snd = u := (rfl)

/-- A path-tree vertex is the root exactly when its path is empty. -/
@[simp]
theorem eq_pathTreeRoot_iff {p : Σ v, G.Path u v} :
    p = G.pathTreeRoot u ↔ p.2.val.Nil := by
  constructor
  · rintro rfl
    exact Walk.nil_nil
  · intro h
    obtain ⟨v, p, hp⟩ := p
    cases p with
    | nil => rfl
    | cons h' p => simp at h

/-- The neighbours of the root are precisely the one-edge paths starting at `u`. -/
@[simp↓]
theorem pathTree_adj_root {p : Σ v, G.Path u v} :
    (G.pathTree u).Adj (G.pathTreeRoot u) p ↔
      ∃ h : G.Adj u p.1, p.2.val = Walk.cons h Walk.nil := by
  simp only [pathTree_adj, pathTreeRoot, Path.nil_coe, Walk.concat_nil,
    Walk.concat_ne_nil, exists_false, or_false]
  exact exists_congr fun _ ↦ eq_comm

/-- The neighbours of the root are precisely the one-edge paths starting at `u`. -/
@[simp↓]
theorem pathTree_adj_root_right {p : Σ v, G.Path u v} :
    (G.pathTree u).Adj p (G.pathTreeRoot u) ↔
      ∃ h : G.Adj u p.1, p.2.val = Walk.cons h Walk.nil := by
  rw [adj_comm, pathTree_adj_root]

/-- Distinct neighbours of a path-tree vertex have distinct endpoints in `G`. -/
theorem pathTree_neighbor_end_injective (G : SimpleGraph V) (u : V) (p : Σ v, G.Path u v) :
    Function.Injective (fun q : (G.pathTree u).neighborSet p ↦ q.val.1) := by
  intro q r he
  apply Subtype.ext
  rcases pathTree_adj.1 q.property with ⟨h, heq⟩ | ⟨h, heq⟩ <;>
    rcases pathTree_adj.1 r.property with ⟨k, her⟩ | ⟨k, her⟩
  · obtain ⟨⟨v, q, hq⟩, hpq⟩ := q
    obtain ⟨⟨w, r, hr⟩, hpr⟩ := r
    dsimp only at he
    subst w
    have hqr : q = r := heq.symm.trans her
    subst r
    rfl
  · exact (Walk.IsPath.end_ne_of_concat_eq (heq.symm ▸ q.val.2.property) her he).elim
  · exact (Walk.IsPath.end_ne_of_concat_eq (her.symm ▸ r.val.2.property) heq he.symm).elim
  · exact Path.sigma_eq_of_concat_eq q.val.2 r.val.2 (heq.trans her.symm)

/-- The neighbours of the root of the path tree, the one-edge paths `uw`, correspond to the
neighbours `w` of `u` in `G` by taking endpoints. -/
def pathTreeRootNeighborSetEquiv (G : SimpleGraph V) (u : V) :
    (G.pathTree u).neighborSet (G.pathTreeRoot u) ≃ G.neighborSet u where
  toFun p := ⟨p.val.1, (pathTree_adj_root.1 p.property).1⟩
  invFun w := ⟨⟨w, Path.singleton ((G.mem_neighborSet u w).1 w.property)⟩,
    pathTree_adj_root.2 ⟨(G.mem_neighborSet u w).1 w.property, rfl⟩⟩
  left_inv _ := G.pathTree_neighbor_end_injective u _ rfl
  right_inv _ := rfl

/-- The correspondence between the root's neighbours and the neighbours of `u` takes the
endpoint of a one-edge path. -/
@[simp]
theorem pathTreeRootNeighborSetEquiv_apply_coe (G : SimpleGraph V) (u : V)
    (p : (G.pathTree u).neighborSet (G.pathTreeRoot u)) :
    (G.pathTreeRootNeighborSetEquiv u p : V) = p.val.1 := (rfl)

/-- The inverse correspondence sends a neighbour `w` of `u` to the one-edge path `uw`. -/
@[simp]
theorem pathTreeRootNeighborSetEquiv_symm_apply_coe (G : SimpleGraph V) (u : V)
    (w : G.neighborSet u) :
    ((G.pathTreeRootNeighborSetEquiv u).symm w : Σ v, G.Path u v) =
      ⟨w, Path.singleton ((G.mem_neighborSet u w).1 w.property)⟩ := (rfl)

/-- A path-tree vertex has degree at most the degree of its endpoint in `G`.
Only the two neighbour sets need to be finite. -/
theorem degree_pathTree_le (G : SimpleGraph V) (u : V) (p : Σ v, G.Path u v)
    [Fintype ((G.pathTree u).neighborSet p)] [Fintype (G.neighborSet p.1)] :
    (G.pathTree u).degree p ≤ G.degree p.1 := by
  simp only [← card_neighborSet_eq_degree]
  refine Fintype.card_le_of_injective
    (fun q : (G.pathTree u).neighborSet p ↦
      (⟨q.val.1, pathTree_adj_end q.property⟩ : G.neighborSet p.1)) ?_
  intro q r hqr
  exact G.pathTree_neighbor_end_injective u p (congrArg Subtype.val hqr)

/-- When `G` is a tree, taking endpoints identifies its path tree at `u` with `G`.
The inverse selects the unique path from `u` to each vertex. -/
noncomputable def IsTree.pathTreeIso (hG : G.IsTree) (u : V) : G.pathTree u ≃g G := by
  classical
  exact {
    toEquiv := Equiv.ofBijective Sigma.fst ⟨by
      rintro ⟨v, p⟩ ⟨w, q⟩ h
      dsimp only at h
      subst w
      have hpq := (hG.isAcyclic.subsingleton_path u v).elim p q
      subst q
      rfl, fun v ↦ ⟨⟨v, (hG.connected u v).some.toPath⟩, rfl⟩⟩
    map_rel_iff' := by
      intro p q
      constructor
      · intro h
        rw [pathTree_adj]
        by_cases hv : p.1 ∈ q.2.val.support
        · exact Or.inl ⟨h, (hG.isAcyclic.path_concat p.2.property q.2.property h hv).symm⟩
        · have hw := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
            p.2.property q.2.property h hv
          exact Or.inr
            ⟨h.symm, (hG.isAcyclic.path_concat q.2.property p.2.property h.symm hw).symm⟩
      · exact pathTree_adj_end }

/-- The path-tree isomorphism for a tree sends each path to its endpoint. -/
@[simp]
theorem IsTree.pathTreeIso_apply (hG : G.IsTree) (u : V) (p : Σ v, G.Path u v) :
    hG.pathTreeIso u p = p.1 := (rfl)

end SimpleGraph
