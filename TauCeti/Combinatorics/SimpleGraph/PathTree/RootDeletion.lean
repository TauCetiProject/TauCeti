/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathTree.Basic

/-!
# Deleting the root of a path tree

A nonempty path starting at `u` has a unique first neighbour `w`. Removing its first edge
leaves a path starting at `w` in the graph with `u` deleted. This identifies the path tree
with its root deleted with the disjoint union of the path trees of that smaller graph,
one for each neighbour of `u`. The disjoint union is expressed using graph maps into a
sigma type and their supremum.

This decomposition is the structural input to induction on the vertex set in identities
for matching polynomials and path trees.

## References

* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), §26.5.
* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §2.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (u : V)

/-- Prepend the edge `uw` to a path of `G - u` starting at the neighbour `w`. -/
def pathTreePrepend (w : G.neighborSet u) {v : ({u}ᶜ : Set V)}
    (p : (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    G.Path u v.val :=
  ⟨Walk.cons ((G.mem_neighborSet u w).1 w.property) (p.val.map (Embedding.induce _).toHom), by
    refine (p.property.map (f := (Embedding.induce _).toHom)
      (Embedding.induce (G := G) _).injective).cons ?_
    simp only [Walk.support_map, List.mem_map]
    rintro ⟨x, -, hx⟩
    exact x.property (Set.mem_singleton_iff.2 hx)⟩

/-- The walk of a prepended path consists of the first edge followed by the mapped tail. -/
@[simp]
theorem pathTreePrepend_val (w : G.neighborSet u) {v : ({u}ᶜ : Set V)}
    (p : (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (G.pathTreePrepend u w p).val =
      Walk.cons ((G.mem_neighborSet u w).1 w.property)
        (p.val.map (Embedding.induce _).toHom) := (rfl)

/-- Prepending an edge increases path length by one. -/
@[simp↓]
theorem length_pathTreePrepend (w : G.neighborSet u) {v : ({u}ᶜ : Set V)}
    (p : (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (G.pathTreePrepend u w p).val.length = p.val.length + 1 := by
  rw [pathTreePrepend_val]
  exact (Walk.length_cons _ _).trans (congrArg (· + 1) (Walk.length_map _ _))

/-- A prepended path is never the root. -/
theorem pathTreePrepend_ne_root (w : G.neighborSet u) {v : ({u}ᶜ : Set V)}
    (p : (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (⟨v.val, G.pathTreePrepend u w p⟩ : Σ v, G.Path u v) ≠ G.pathTreeRoot u := by
  rw [ne_eq, eq_pathTreeRoot_iff, pathTreePrepend_val]
  exact Walk.not_nil_cons

/-- The first neighbour and the remaining path are uniquely determined by a nonempty path. -/
theorem pathTreePrepend_injective : Function.Injective
    (fun p : Σ w : G.neighborSet u,
      Σ v, (G.induce ({u}ᶜ : Set V)).Path
        ⟨w, G.neighborSet_subset_compl u w.property⟩ v ↦
        (⟨p.2.1.val, G.pathTreePrepend u p.1 p.2.2⟩ : Σ v, G.Path u v)) := by
  rintro ⟨⟨w, hw⟩, ⟨⟨v, hv⟩, p, hp⟩⟩ ⟨⟨w', hw'⟩, ⟨⟨v', hv'⟩, q, hq⟩⟩ he
  have hend := congrArg Sigma.fst he
  dsimp only at hend
  subst v'
  have hwalk := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
  rw [pathTreePrepend_val, pathTreePrepend_val] at hwalk
  obtain ⟨hw, ht⟩ := Walk.cons.inj hwalk
  dsimp only at hw
  subst w'
  have hpq := Walk.map_injective_of_injective (Embedding.induce (G := G) _).injective _ _
    (eq_of_heq ht)
  dsimp only at hpq
  subst q
  rfl

/-- Every vertex other than the root has a first edge and a tail in `G - u`. -/
theorem exists_pathTreePrepend {p : Σ v, G.Path u v} (hp : p ≠ G.pathTreeRoot u) :
    ∃ (w : G.neighborSet u)
      (q : Σ v, (G.induce ({u}ᶜ : Set V)).Path
        ⟨w, G.neighborSet_subset_compl u w.property⟩ v),
      (⟨q.1.val, G.pathTreePrepend u w q.2⟩ : Σ v, G.Path u v) = p := by
  obtain ⟨v, p, hp'⟩ := p
  cases p with
  | nil => exact (hp (by simp [pathTreeRoot_def, ← Path.nil_coe])).elim
  | @cons _ w _ h p =>
    obtain ⟨hpath, havoid⟩ := (Walk.cons_isPath_iff h p).1 hp'
    have hs : ∀ x ∈ p.support, x ∈ ({u}ᶜ : Set V) := by
      intro x hx hxu
      exact havoid (hxu ▸ hx)
    refine ⟨⟨w, h⟩, ⟨⟨v, hs _ p.end_mem_support⟩,
      ⟨p.induce _ hs, Walk.isPath_induce.2 hpath⟩⟩, ?_⟩
    apply Sigma.mk.inj_iff.2
    exact ⟨rfl, heq_of_eq (Subtype.ext (by simp))⟩

/-- Prepending the same first edge preserves and reflects adjacency of paths. -/
@[simp↓]
theorem pathTreePrepend_adj (w : G.neighborSet u)
    (p q : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (G.pathTree u).Adj ⟨p.1.val, G.pathTreePrepend u w p.2⟩
      ⟨q.1.val, G.pathTreePrepend u w q.2⟩ ↔
        ((G.induce ({u}ᶜ : Set V)).pathTree
          ⟨w, G.neighborSet_subset_compl u w.property⟩).Adj p q := by
  rw [pathTree_adj, pathTree_adj]
  have extension (p q : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
      (∃ h : G.Adj p.1.val q.1.val,
        (G.pathTreePrepend u w p.2).val.concat h = (G.pathTreePrepend u w q.2).val) ↔
      ∃ h : (G.induce ({u}ᶜ : Set V)).Adj p.1 q.1, p.2.val.concat h = q.2.val := by
    constructor
    · rintro ⟨h, he⟩
      refine ⟨induce_adj.2 h, ?_⟩
      apply Walk.map_injective_of_injective (f := (Embedding.induce _).toHom)
        (Embedding.induce (G := G) _).injective
      have he' : Walk.cons ((G.mem_neighborSet u w).1 w.property)
          ((p.2.val.concat (induce_adj.2 h)).map (Embedding.induce _).toHom) =
          Walk.cons ((G.mem_neighborSet u w).1 w.property)
            (q.2.val.map (Embedding.induce _).toHom) := by
        rw [pathTreePrepend_val, pathTreePrepend_val] at he
        -- Map the tail equation; concatenating a cons walk retains its first edge.
        simp only [Walk.concat_eq_append, Walk.map_append, Walk.map_cons, Walk.map_nil]
        exact he
      exact eq_of_heq (Walk.cons.inj he').2
    · rintro ⟨h, he⟩
      refine ⟨induce_adj.1 h, ?_⟩
      have he' := congrArg (fun p ↦ Walk.cons ((G.mem_neighborSet u w).1 w.property)
        (p.map (Embedding.induce _).toHom)) he
      rw [pathTreePrepend_val, pathTreePrepend_val]
      exact (Walk.concat_cons _ _ _).trans (by
        simp only [Walk.concat_eq_append, Walk.map_append, Walk.map_cons, Walk.map_nil] at he'
        exact he')
  exact or_congr (extension p q) (extension q p)

/-- Adjacent nonroot paths have the same first neighbour of the root. -/
theorem eq_of_pathTreePrepend_adj (w w' : G.neighborSet u)
    (p : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v)
    (q : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w', G.neighborSet_subset_compl u w'.property⟩ v)
    (h : (G.pathTree u).Adj ⟨p.1.val, G.pathTreePrepend u w p.2⟩
      ⟨q.1.val, G.pathTreePrepend u w' q.2⟩) : w = w' := by
  have first (w w' : G.neighborSet u)
      (p : Σ v, (G.induce ({u}ᶜ : Set V)).Path
        ⟨w, G.neighborSet_subset_compl u w.property⟩ v)
      (q : Σ v, (G.induce ({u}ᶜ : Set V)).Path
        ⟨w', G.neighborSet_subset_compl u w'.property⟩ v)
      (h : G.Adj p.1.val q.1.val)
      (he : (G.pathTreePrepend u w p.2).val.concat h =
        (G.pathTreePrepend u w' q.2).val) : w = w' := by
    rw [pathTreePrepend_val, pathTreePrepend_val] at he
    have he' := (Walk.concat_cons _ _ _).symm.trans he
    exact Subtype.ext (Walk.cons.inj he').1
  rcases pathTree_adj.1 h with ⟨h, he⟩ | ⟨h, he⟩
  · exact first w w' p q h he
  · exact (first w' w q p h he).symm

/-- Deleting the root of the path tree gives the disjoint union, indexed by neighbours `w`
of `u`, of the path trees of `G - u` rooted at `w`. The source represents the disjoint union
as the supremum of graph maps into the sigma type. The forward map prepends the edge `uw`. -/
noncomputable def pathTreeRootDeletionIso :
    (⨆ w : G.neighborSet u,
      ((G.induce ({u}ᶜ : Set V)).pathTree
        ⟨w, G.neighborSet_subset_compl u w.property⟩).map
          (Function.Embedding.sigmaMk w)) ≃g
    (G.pathTree u).induce ({G.pathTreeRoot u}ᶜ : Set (Σ v, G.Path u v)) where
  toEquiv := Equiv.ofBijective
    (fun p ↦ ⟨⟨p.2.1.val, G.pathTreePrepend u p.1 p.2.2⟩,
      G.pathTreePrepend_ne_root u p.1 p.2.2⟩)
    ⟨fun _ _ h ↦ G.pathTreePrepend_injective u (congrArg Subtype.val h), by
      intro p
      obtain ⟨w, q, hq⟩ := G.exists_pathTreePrepend u p.property
      exact ⟨⟨w, q⟩, Subtype.ext hq⟩⟩
  map_rel_iff' := by
    rintro ⟨w, p⟩ ⟨w', q⟩
    simp only [induce_adj]
    constructor
    · intro h
      obtain rfl := G.eq_of_pathTreePrepend_adj u w w' p q h
      exact iSup_adj.2 ⟨w, (map_adj _ _ _ _).2
        ⟨p, q, (G.pathTreePrepend_adj u w p q).1 h, rfl, rfl⟩⟩
    · intro h
      obtain ⟨w'', h⟩ := iSup_adj.1 h
      obtain ⟨p', q', hpq, hp, hq⟩ := (map_adj _ _ _ _).1 h
      cases hp
      cases hq
      exact (G.pathTreePrepend_adj u _ _ _).2 hpq

/-- The root-deletion isomorphism sends a branch path to the path with its first edge restored. -/
@[simp]
theorem pathTreeRootDeletionIso_apply_val (w : G.neighborSet u)
    (p : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (G.pathTreeRootDeletionIso u ⟨w, p⟩).val =
      ⟨p.1.val, G.pathTreePrepend u w p.2⟩ := (rfl)

/-- The inverse root-deletion isomorphism removes the first edge and remembers its neighbour. -/
@[simp]
theorem pathTreeRootDeletionIso_symm_apply (w : G.neighborSet u)
    (p : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (G.pathTreeRootDeletionIso u).symm
      ⟨⟨p.1.val, G.pathTreePrepend u w p.2⟩, G.pathTreePrepend_ne_root u w p.2⟩ = ⟨w, p⟩ :=
  (G.pathTreeRootDeletionIso u).symm_apply_apply ⟨w, p⟩

end SimpleGraph
