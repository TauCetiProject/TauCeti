/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathTree.Basic
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Deleting the root of a path tree

A nonempty path starting at `u` has a unique first neighbour `w`. Removing its first edge
leaves a path starting at `w` in the graph with `u` deleted. This identifies the path tree
with its root deleted with the disjoint union of the path trees of that smaller graph,
one for each neighbour of `u`. The disjoint union is expressed using graph maps into a
sigma type and their supremum.

This decomposition is the structural input to induction on the vertex set in identities
for matching polynomials and path trees. Individually, each branch is the image of the graph
embedding `SimpleGraph.pathTreePrependEmbedding`, and its range consists of the paths with a
given second vertex (`SimpleGraph.range_pathTreePrependEmbedding`). Adjacent nonroot paths lie in
the same branch (`SimpleGraph.snd_eq_of_pathTree_adj`).

## References

* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), §26.5.
* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §2.
* Carles Marín, [MSS/PathTree.lean](https://github.com/karlesmarin/godsil-gutman-lean/blob/9614b005907e423a34cf61c4f71411a341ca30ce/MSS/PathTree.lean)
  and [MSS/Divisibility.lean](https://github.com/karlesmarin/godsil-gutman-lean/blob/9614b005907e423a34cf61c4f71411a341ca30ce/MSS/Divisibility.lean):
  the branch arguments prepend the root edge, cancel it for injectivity, and preserve
  one-edge extension within a branch while excluding edges between branches. Here the
  smaller graph is induced on the complement of the root.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (u : V)

/-- Prepend the edge `uw` to a path of `G - u` starting at the neighbour `w`. -/
def pathTreePrepend (w : G.neighborSet u) {v : ({u}ᶜ : Set V)}
    (p : (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    G.Path u v.val :=
  let q := p.mapEmbedding (Embedding.induce _)
  ⟨Walk.cons ((G.mem_neighborSet u w).1 w.property) q.val,
    q.property.cons fun hu ↦ p.val.forall_mem_support_map_induce u hu (by simp)⟩

/-- The walk of a prepended path consists of the first edge followed by the mapped tail. -/
@[simp]
theorem pathTreePrepend_val (w : G.neighborSet u) {v : ({u}ᶜ : Set V)}
    (p : (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (G.pathTreePrepend u w p).val =
      Walk.cons ((G.mem_neighborSet u w).1 w.property)
        (p.val.map (Embedding.induce _).toHom) := (rfl)

/-- The first neighbour and the remaining path are uniquely determined by a nonempty path. -/
private theorem pathTreePrepend_sigma_injective : Function.Injective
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
private theorem exists_pathTreePrepend {p : Σ v, G.Path u v} (hp : p ≠ G.pathTreeRoot u) :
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
    refine exists_congr fun h ↦ ?_
    have hc : (G.pathTreePrepend u w p.2).val.concat h =
        Walk.cons ((G.mem_neighborSet u w).1 w.property)
          ((p.2.val.concat (induce_adj.2 h)).map (Embedding.induce _).toHom) := by
      rw [pathTreePrepend_val]
      exact (Walk.concat_cons _ _ _).trans
        (congrArg (Walk.cons ((G.mem_neighborSet u w).1 w.property)) (Walk.map_concat ..).symm)
    rw [hc, pathTreePrepend_val]
    constructor
    · intro he
      exact Walk.map_injective_of_injective (f := (Embedding.induce _).toHom)
        (Embedding.induce (G := G) _).injective _ _ (eq_of_heq (Walk.cons.inj he).2)
    · intro he
      exact congrArg (fun r ↦ Walk.cons ((G.mem_neighborSet u w).1 w.property)
        (r.map (Embedding.induce _).toHom)) he
  exact or_congr (extension p q) (extension q p)

/-- Adjacent nonroot paths have the same first neighbour of the root. -/
private theorem neighbor_eq_of_pathTreePrepend_adj (w w' : G.neighborSet u)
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
    (G.pathTree u).induce ({G.pathTreeRoot u}ᶜ : Set (Σ v, G.Path u v)) :=
  RelIso.ofBijective
    (Set.codRestrict
      (fun p ↦ (⟨p.2.1.val, G.pathTreePrepend u p.1 p.2.2⟩ : Σ v, G.Path u v))
      ({G.pathTreeRoot u}ᶜ : Set (Σ v, G.Path u v))
      (by
        intro p
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, eq_pathTreeRoot_iff, pathTreePrepend_val]
        exact Walk.not_nil_cons))
    ⟨(G.pathTreePrepend_sigma_injective u).codRestrict _, by
      intro p
      obtain ⟨w, q, hq⟩ := G.exists_pathTreePrepend u p.property
      exact ⟨⟨w, q⟩, Subtype.ext hq⟩⟩
    (by
      rintro ⟨w, p⟩ ⟨w', q⟩
      simp only [Set.val_codRestrict_apply, induce_adj]
      constructor
      · intro h
        obtain rfl := G.neighbor_eq_of_pathTreePrepend_adj u w w' p q h
        exact (iSup_map_sigmaMk_adj
          (fun w : G.neighborSet u ↦ (G.induce ({u}ᶜ : Set V)).pathTree
            ⟨w, G.neighborSet_subset_compl u w.property⟩) w p q).2
          ((G.pathTreePrepend_adj u w p q).1 h)
      · intro h
        have hw : w = w' := by
          by_contra hne
          exact not_adj_iSup_map_sigmaMk_of_fst_ne _ hne h
        subst w'
        exact (G.pathTreePrepend_adj u w p q).2 ((iSup_map_sigmaMk_adj
          (fun w : G.neighborSet u ↦ (G.induce ({u}ᶜ : Set V)).pathTree
            ⟨w, G.neighborSet_subset_compl u w.property⟩) w p q).1 h))

/-- The root-deletion isomorphism sends a branch path to the path with its first edge restored. -/
@[simp]
theorem pathTreeRootDeletionIso_apply_val (w : G.neighborSet u)
    (p : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    (G.pathTreeRootDeletionIso u ⟨w, p⟩).val =
      ⟨p.1.val, G.pathTreePrepend u w p.2⟩ := (rfl)

/-- The branch index of a nonroot path is its second vertex. -/
@[simp]
theorem pathTreeRootDeletionIso_symm_apply_fst
    (p : ({G.pathTreeRoot u}ᶜ : Set (Σ v, G.Path u v))) :
    ((G.pathTreeRootDeletionIso u).symm p).1.val = p.val.2.val.snd := by
  obtain ⟨⟨w, q⟩, rfl⟩ := (G.pathTreeRootDeletionIso u).surjective p
  rw [RelIso.symm_apply_apply, pathTreeRootDeletionIso_apply_val, pathTreePrepend_val]
  exact (Walk.snd_cons (q.2.val.map (Embedding.induce _).toHom)
    ((G.mem_neighborSet u w).1 w.property)).symm

/-- Mapping the inverse's tail back to `G` removes the original path's first edge.
The equality is heterogeneous because both endpoints are retained in the inverse. -/
@[simp]
theorem pathTreeRootDeletionIso_symm_apply_tail
    (p : ({G.pathTreeRoot u}ᶜ : Set (Σ v, G.Path u v))) :
    HEq (((G.pathTreeRootDeletionIso u).symm p).2.2.val.map (Embedding.induce _).toHom)
      p.val.2.val.tail := by
  obtain ⟨⟨w, q⟩, rfl⟩ := (G.pathTreeRootDeletionIso u).surjective p
  rw [RelIso.symm_apply_apply, pathTreeRootDeletionIso_apply_val, pathTreePrepend_val]
  exact (eqRec_heq (φ := fun x ↦ G.Walk x q.1.val)
    (Walk.getVert_zero (q.2.val.map (Embedding.induce _).toHom)).symm
    (q.2.val.map (Embedding.induce _).toHom)).symm.trans
      (heq_of_eq (Walk.tail_cons ((G.mem_neighborSet u w).1 w.property)
        (q.2.val.map (Embedding.induce _).toHom))).symm

/-- Prepending the edge `uw` embeds the path tree of `G - u` at a neighbour `w` of `u` into the
path tree of `G` at `u`. Its range is the branch of paths whose second vertex is `w`
(`SimpleGraph.range_pathTreePrependEmbedding`). -/
def pathTreePrependEmbedding (w : G.neighborSet u) :
    (G.induce ({u}ᶜ : Set V)).pathTree ⟨w, G.neighborSet_subset_compl u w.property⟩ ↪g
      G.pathTree u where
  toFun p := ⟨p.1.val, G.pathTreePrepend u w p.2⟩
  inj' p q h := by
    have hpq := (G.pathTreeRootDeletionIso u).injective (a₁ := ⟨w, p⟩) (a₂ := ⟨w, q⟩)
      (Subtype.ext (by rwa [pathTreeRootDeletionIso_apply_val, pathTreeRootDeletionIso_apply_val]))
    exact eq_of_heq (Sigma.mk.inj_iff.1 hpq).2
  map_rel_iff' {p q} := G.pathTreePrepend_adj u w p q

/-- The embedding of a branch keeps the endpoint of a path and prepends the edge `uw`. -/
@[simp]
theorem pathTreePrependEmbedding_apply (w : G.neighborSet u)
    (p : Σ v, (G.induce ({u}ᶜ : Set V)).Path
      ⟨w, G.neighborSet_subset_compl u w.property⟩ v) :
    G.pathTreePrependEmbedding u w p = ⟨p.1.val, G.pathTreePrepend u w p.2⟩ := (rfl)

/-- The root of the path tree lies in no branch: its second vertex is `u` itself, not a
neighbour `w` of `u`. -/
theorem pathTreeRoot_notMem_setOf_snd_eq (w : G.neighborSet u) :
    G.pathTreeRoot u ∉ {p : Σ v, G.Path u v | p.2.val.snd = w.val} := fun h ↦
  ((G.mem_neighborSet u w).1 w.property).ne ((G.snd_pathTreeRoot u).symm.trans h)

/-- The branch of the path tree at a neighbour `w` of `u`, the image of the path tree of
`G - u` at `w`, consists of the paths whose second vertex is `w`. -/
theorem range_pathTreePrependEmbedding (w : G.neighborSet u) :
    Set.range (G.pathTreePrependEmbedding u w) = {p | p.2.val.snd = w.val} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rw [Set.mem_ofPred_eq, pathTreePrependEmbedding_apply, pathTreePrepend_val]
    exact Walk.snd_cons _ _
  · intro hp
    rw [Set.mem_ofPred_eq] at hp
    have hne : p ≠ G.pathTreeRoot u := by
      rintro rfl
      exact G.pathTreeRoot_notMem_setOf_snd_eq u w hp
    obtain ⟨⟨w', q⟩, hq⟩ := (G.pathTreeRootDeletionIso u).surjective ⟨p, hne⟩
    have hw : w' = w := by
      apply Subtype.ext
      have hsymm : (G.pathTreeRootDeletionIso u).symm ⟨p, hne⟩ = ⟨w', q⟩ := by
        rw [← hq, RelIso.symm_apply_apply]
      have hfst := G.pathTreeRootDeletionIso_symm_apply_fst u ⟨p, hne⟩
      rw [hsymm] at hfst
      exact hfst.trans hp
    subst hw
    refine ⟨q, ?_⟩
    rw [pathTreePrependEmbedding_apply, ← pathTreeRootDeletionIso_apply_val, hq]

/-- The embedding of a branch sends the root to the one-edge path from `u` to `w`, the root's
neighbour in the path tree of `G` that ends at `w`. -/
theorem pathTreePrependEmbedding_pathTreeRoot {p : Σ v, G.Path u v} (h : G.Adj u p.1)
    (hp : p.2.val = Walk.cons h Walk.nil) :
    G.pathTreePrependEmbedding u ⟨p.1, h⟩ ((G.induce ({u}ᶜ : Set V)).pathTreeRoot _) = p := by
  obtain ⟨v, q, hq⟩ := p
  rw [pathTreeRoot_def, pathTreePrependEmbedding_apply]
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  simp only at hp
  simp [hp, pathTreePrepend_val]

variable {G u} in
/-- Two adjacent vertices of the path tree, neither of them the root, are paths with the same
second vertex. -/
theorem snd_eq_of_pathTree_adj {p q : Σ v, G.Path u v} (hpq : (G.pathTree u).Adj p q)
    (hp : p ≠ G.pathTreeRoot u) (hq : q ≠ G.pathTreeRoot u) :
    p.2.val.snd = q.2.val.snd := by
  let e := G.pathTreeRootDeletionIso u
  have hind : ((G.pathTree u).induce {G.pathTreeRoot u}ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ := induce_adj.2 hpq
  have hadj := e.symm.map_adj_iff.2 hind
  have hfst : (e.symm ⟨p, hp⟩).1 = (e.symm ⟨q, hq⟩).1 := by
    by_contra hne
    exact not_adj_iSup_map_sigmaMk_of_fst_ne _ hne hadj
  rw [← G.pathTreeRootDeletionIso_symm_apply_fst u ⟨p, hp⟩,
    ← G.pathTreeRootDeletionIso_symm_apply_fst u ⟨q, hq⟩, hfst]

end SimpleGraph
