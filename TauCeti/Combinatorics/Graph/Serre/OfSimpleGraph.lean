/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import TauCeti.Combinatorics.Graph.Serre.Aut
public import TauCeti.Combinatorics.Graph.Serre.Convex.Basic
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Forest
public import TauCeti.Combinatorics.Graph.Serre.CyclicallyReduced
public import TauCeti.Combinatorics.Graph.Serre.Tree
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Backtracking
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.List.Chain

/-!
# Connectivity and trees of the Serre graph of a simple graph

The Serre graph `G.toSerreGraph` of a simple graph `G` has the darts of `G` as its directed
edges. A walk of `G` and a path of `G.toSerreGraph` are both a composable sequence of darts, and
this file identifies them: `SimpleGraph.Walk.toSerrePath` and `SimpleGraph.serrePathToWalk` are
mutually inverse and preserve the dart sequence, concatenation and reversal.

Under this identification a Serre path is reduced exactly when the walk never traverses a dart
and then its reverse. Every trail of `G` (a walk without repeated edges), in particular every
path, is such a walk, and in an acyclic graph the paths are the only ones. Hence connectedness,
acyclicity and the tree property of `G.toSerreGraph` in the sense of Serre agree with the
corresponding notions for `G`; for connectedness and trees both sides require a vertex.

Conversely, a Serre graph in which every vertex is the source of at most one dart whose target is
not higher, for some height function with values in a linear order, is acyclic: it has no loop,
and it maps locally injectively to the Serre graph of the simple graph joining the two ends of
each dart, which is acyclic by the height criterion for simple graphs.

## Main declarations

* `SimpleGraph.Walk.serrePathEquiv`: walks of `G` are the paths of `G.toSerreGraph`.
* `SimpleGraph.Walk.isReduced_toSerrePath_iff`: the Serre path of a walk is reduced exactly when
  the walk does not backtrack.
* `SimpleGraph.Walk.isReduced_toSerrePath_map_iff`,
  `SimpleGraph.Walk.isReduced_toSerrePath_induce_iff`: mapping along an injective homomorphism or
  restricting to an induced subgraph preserves and reflects reducedness of the Serre path.
* `SimpleGraph.support_serrePathToWalk_reduce_sublist`: the support of the reduced walk is a
  sublist of the original walk's support.
* `SimpleGraph.Walk.isCyclicallyReduced_toSerrePath_iff`: the Serre path of a closed walk is
  cyclically reduced exactly when the walk is a non-backtracking cycle.
* `SimpleGraph.IsAcyclic.isReduced_toSerrePath_iff`: in an acyclic graph, the Serre path of a walk
  is reduced exactly when the walk is a path.
* `SimpleGraph.preconnected_toSerreGraph_iff`, `SimpleGraph.connected_toSerreGraph_iff`:
  `G.toSerreGraph` is (pre)connected exactly when `G` is.
* `SimpleGraph.isAcyclic_toSerreGraph_iff`, `SimpleGraph.isTree_toSerreGraph_iff`:
  `G.toSerreGraph` is acyclic, respectively a tree, exactly when `G` is.
* `SimpleGraph.IsAcyclic.isConvex_toSerreGraph`: in a forest, a set of vertices that induces a
  preconnected subgraph is convex in the Serre graph.
* `SimpleGraph.IsTree.isConvex_toSerreGraph_iff`: in a tree, these are all the convex sets.
* `SimpleGraph.toSerreGraphAut`: graph automorphisms of `G` as automorphisms of its Serre graph.
* `TauCeti.SerreGraph.isAcyclic_of_forall_src_eq_le_eq`: the height criterion for acyclicity of a
  Serre graph.
* `TauCeti.SerreGraph.isTree_iff_isTree_supportGraph_univ`: a Serre graph is a tree exactly when it
  has no loop and no parallel darts and its simple support is a tree.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.1 (Definition 1) and §2.2.
* I. Kapovich, R. Weidmann and A. Myasnikov, *Foldings, graphs of groups and the membership
  problem*, §2, Convention 2.1 (reduced edge-paths).
-/

public section

universe u

namespace SimpleGraph

open TauCeti TauCeti.SerreGraph

variable {V : Type u} (G : SimpleGraph V)

/-- The arrow of the Serre graph of `G` from `u` to `v` given by an adjacency of `u` and `v`:
the dart `(u, v)`. -/
def toSerreGraphArrow {u v : V} (h : G.Adj u v) :
    @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver u v :=
  ⟨⟨(u, v), h⟩, rfl, G.toSerreGraph_tgt _⟩

@[simp] theorem toSerreGraphArrow_val {u v : V} (h : G.Adj u v) :
    (G.toSerreGraphArrow h).val = ⟨(u, v), h⟩ := (rfl)

/-- The ends of an arrow of the Serre graph of `G` are adjacent. -/
theorem adj_of_toSerreGraph_hom {u v : V}
    (e : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver u v) : G.Adj u v := by
  obtain ⟨d, rfl, rfl⟩ := e
  exact d.adj

/-- An arrow of the Serre graph of `G` is the arrow of the adjacency of its ends. -/
theorem toSerreGraphArrow_adj_of_toSerreGraph_hom {u v : V}
    (e : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver u v) :
    G.toSerreGraphArrow (G.adj_of_toSerreGraph_hom e) = e := by
  obtain ⟨d, rfl, rfl⟩ := e
  rfl

/-- Reversing the arrow of an adjacency gives the arrow of the symmetric adjacency. -/
@[simp] theorem reverse_toSerreGraphArrow {u v : V} (h : G.Adj u v) :
    Quiver.reverse (G.toSerreGraphArrow h) = G.toSerreGraphArrow h.symm :=
  Subtype.ext ((G.toSerreGraph.reverse_val _).trans rfl)

namespace Walk

variable {G}

/-- A walk of a simple graph as a path of its Serre graph, traversing the same darts. -/
def toSerrePath {u : V} : ∀ {v : V}, G.Walk u v → G.toSerreGraph.Path u v
  | _, .nil => .nil
  | _, .cons h p => (G.toSerreGraphArrow h).toPath.comp p.toSerrePath

@[simp] theorem toSerrePath_nil (u : V) :
    (Walk.nil : G.Walk u u).toSerrePath = Quiver.Path.nil := (rfl)

@[simp] theorem toSerrePath_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).toSerrePath = (G.toSerreGraphArrow h).toPath.comp p.toSerrePath := (rfl)

/-- The Serre path of a walk traverses the darts of the walk. -/
@[simp] theorem darts_toSerrePath {u v : V} (p : G.Walk u v) :
    Path.darts G.toSerreGraph p.toSerrePath = p.darts := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- The Serre path of a walk has the length of the walk. -/
@[simp] theorem length_toSerrePath {u v : V} (p : G.Walk u v) :
    p.toSerrePath.length = p.length := by
  rw [← Path.length_darts G.toSerreGraph, darts_toSerrePath, length_darts]

/-- Concatenation of walks corresponds to path composition. -/
@[simp] theorem toSerrePath_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).toSerrePath = p.toSerrePath.comp q.toSerrePath := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Quiver.Path.comp_assoc]

/-- Appending an edge to a walk appends its arrow to the Serre path. -/
@[simp] theorem toSerrePath_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).toSerrePath = p.toSerrePath.cons (G.toSerreGraphArrow h) := by
  simp [concat_eq_append, Quiver.Hom.toPath]

/-- Reversal of walks corresponds to path reversal. -/
@[simp] theorem toSerrePath_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.toSerrePath = p.toSerrePath.reverse := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- The Serre path of a walk is reduced exactly when no dart of the walk is followed by its
reverse. -/
theorem isReduced_toSerrePath_iff {u v : V} (p : G.Walk u v) :
    Path.IsReduced G.toSerreGraph p.toSerrePath ↔ p.darts.IsChain fun d d' => d' ≠ d.symm := by
  rw [Path.isReduced_iff_isChain, darts_toSerrePath]
  -- The reversal of the Serre graph is `Dart.symm` by definition.
  rfl

/-- The Serre path of a closed walk is cyclically reduced exactly when the walk is a
non-backtracking cycle: it does not backtrack, also not from its last dart to its first. -/
theorem isCyclicallyReduced_toSerrePath_iff {u : V} (p : G.Walk u u) :
    Path.IsCyclicallyReduced G.toSerreGraph p.toSerrePath ↔ p.IsNonBacktrackingCycle := by
  rw [Path.isCyclicallyReduced_iff_isChain, darts_toSerrePath, List.isChain_append_self_iff,
    isNonBacktrackingCycle_iff_chain]
  -- The reversal of the Serre graph is `Dart.symm` by definition.
  rfl

/-- The Serre path of a trail of a simple graph is reduced. -/
theorem IsTrail.isReduced_toSerrePath {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    Path.IsReduced G.toSerreGraph p.toSerrePath :=
  (isReduced_toSerrePath_iff p).mpr hp.isChain_ne_symm_darts

/-- Mapping a walk along an injective graph homomorphism preserves and reflects reducedness of its
Serre path. -/
theorem isReduced_toSerrePath_map_iff {W : Type*} {H : SimpleGraph W} {f : G →g H}
    (hf : Function.Injective f) {u v : V} (p : G.Walk u v) :
    Path.IsReduced H.toSerreGraph (p.map f).toSerrePath ↔
      Path.IsReduced G.toSerreGraph p.toSerrePath := by
  rw [isReduced_toSerrePath_iff, isReduced_toSerrePath_iff, Walk.darts_map, List.isChain_map]
  refine ⟨fun h => h.imp fun d d' hne heq => hne (by rw [heq, Hom.mapDart_symm]),
    fun h => h.imp fun d d' hne heq => hne (f.mapDart_injective hf (by rwa [Hom.mapDart_symm]))⟩

/-- Restricting a walk to an induced subgraph preserves and reflects reducedness of its Serre
path. -/
@[simp] theorem isReduced_toSerrePath_induce_iff {s : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ w ∈ p.support, w ∈ s) :
    Path.IsReduced (G.induce s).toSerreGraph (p.induce s hp).toSerrePath ↔
      Path.IsReduced G.toSerreGraph p.toSerrePath := by
  have h := isReduced_toSerrePath_map_iff (G := G.induce s) (H := G)
    (f := (Embedding.induce s).toHom) Subtype.val_injective (p.induce s hp)
  rw [Walk.map_induce] at h
  exact h.symm

end Walk

/-- In an acyclic simple graph, the Serre path of a walk is reduced exactly when the walk is a
path. -/
theorem IsAcyclic.isReduced_toSerrePath_iff {G : SimpleGraph V} (hG : G.IsAcyclic) {u v : V}
    (p : G.Walk u v) : Path.IsReduced G.toSerreGraph p.toSerrePath ↔ p.IsPath :=
  (Walk.isReduced_toSerrePath_iff p).trans (hG.isPath_iff_isChain_darts p).symm

/-- A path of the Serre graph of a simple graph as a walk, traversing the same darts. -/
def serrePathToWalk {u : V} : ∀ {v : V}, G.toSerreGraph.Path u v → G.Walk u v
  | _, .nil => .nil
  | _, .cons p e => (serrePathToWalk p).concat (G.adj_of_toSerreGraph_hom e)

@[simp] theorem serrePathToWalk_nil (u : V) :
    G.serrePathToWalk (Quiver.Path.nil : G.toSerreGraph.Path u u) = .nil := (rfl)

@[simp] theorem serrePathToWalk_cons {u v w : V} (p : G.toSerreGraph.Path u v)
    (e : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver v w) :
    G.serrePathToWalk (p.cons e) =
      (G.serrePathToWalk p).concat (G.adj_of_toSerreGraph_hom e) := (rfl)

/-- The walk of a Serre path has that path as its Serre path. -/
@[simp] theorem toSerrePath_serrePathToWalk {u v : V} (p : G.toSerreGraph.Path u v) :
    (G.serrePathToWalk p).toSerrePath = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [serrePathToWalk_cons, Walk.toSerrePath_concat, ih,
      toSerreGraphArrow_adj_of_toSerreGraph_hom]

/-- The walk of a Serre path traverses the darts of the path. -/
@[simp] theorem darts_serrePathToWalk {u v : V} (p : G.toSerreGraph.Path u v) :
    (G.serrePathToWalk p).darts = Path.darts G.toSerreGraph p := by
  rw [← Walk.darts_toSerrePath, toSerrePath_serrePathToWalk]

/-- The Serre path of a walk has that walk as its walk. -/
@[simp] theorem serrePathToWalk_toSerrePath {u v : V} (p : G.Walk u v) :
    G.serrePathToWalk p.toSerrePath = p :=
  Walk.darts_injective (by simp)

/-- The walks of a simple graph between two vertices are the paths of its Serre graph between
them. -/
def Walk.serrePathEquiv (u v : V) : G.Walk u v ≃ G.toSerreGraph.Path u v where
  toFun := Walk.toSerrePath
  invFun := G.serrePathToWalk
  left_inv := G.serrePathToWalk_toSerrePath
  right_inv := G.toSerrePath_serrePathToWalk

@[simp] theorem Walk.serrePathEquiv_apply {u v : V} (p : G.Walk u v) :
    Walk.serrePathEquiv G u v p = p.toSerrePath := (rfl)

@[simp] theorem Walk.serrePathEquiv_symm_apply {u v : V} (p : G.toSerreGraph.Path u v) :
    (Walk.serrePathEquiv G u v).symm p = G.serrePathToWalk p := (rfl)

/-- Path composition corresponds to concatenation of walks. -/
@[simp] theorem serrePathToWalk_comp {u v w : V} (p : G.toSerreGraph.Path u v)
    (q : G.toSerreGraph.Path v w) :
    G.serrePathToWalk (p.comp q) = (G.serrePathToWalk p).append (G.serrePathToWalk q) :=
  (Walk.serrePathEquiv G u w).injective (by simp)

/-- Path reversal corresponds to reversal of walks. -/
@[simp] theorem serrePathToWalk_reverse {u v : V} (p : G.toSerreGraph.Path u v) :
    G.serrePathToWalk p.reverse = (G.serrePathToWalk p).reverse :=
  (Walk.serrePathEquiv G v u).injective (by simp)

/-- The walk of a Serre path has the length of the path. -/
@[simp] theorem length_serrePathToWalk {u v : V} (p : G.toSerreGraph.Path u v) :
    (G.serrePathToWalk p).length = p.length := by
  rw [← Walk.length_toSerrePath, toSerrePath_serrePathToWalk]

/-- The vertices visited by the free reduction of a walk form a sublist of the walk's support. -/
theorem support_serrePathToWalk_reduce_sublist {u v : V} (p : G.Walk u v) :
    (G.serrePathToWalk (Path.reduce G.toSerreGraph p.toSerrePath)).support.Sublist p.support := by
  have hdarts :
      (G.serrePathToWalk (Path.reduce G.toSerreGraph p.toSerrePath)).darts.Sublist p.darts := by
    rw [G.darts_serrePathToWalk, ← Walk.darts_toSerrePath]
    exact Path.darts_reduce_sublist G.toSerreGraph p.toSerrePath
  rw [← Walk.cons_map_snd_darts, ← Walk.cons_map_snd_darts]
  exact List.Sublist.cons_cons u (hdarts.map (·.snd))

/-- The Serre graph of a simple graph is preconnected exactly when the simple graph is. -/
theorem preconnected_toSerreGraph_iff : G.toSerreGraph.Preconnected ↔ G.Preconnected := by
  rw [preconnected_iff]
  exact forall₂_congr fun u v => (Walk.serrePathEquiv G u v).nonempty_congr.symm

/-- The Serre graph of a simple graph is connected exactly when the simple graph is. -/
theorem connected_toSerreGraph_iff : G.toSerreGraph.Connected ↔ G.Connected := by
  rw [SerreGraph.connected_iff, preconnected_toSerreGraph_iff, SimpleGraph.connected_iff,
    and_comm]
  -- The vertex type of the Serre graph is `V` by definition.
  rfl

/-- The Serre graph of a simple graph is acyclic exactly when the simple graph is. -/
theorem isAcyclic_toSerreGraph_iff : G.toSerreGraph.IsAcyclic ↔ G.IsAcyclic := by
  refine ⟨fun h => isAcyclic_iff_subsingleton_path.mpr fun v w => ⟨fun p q => Subtype.ext ?_⟩,
    fun h => (isAcyclic_iff _).mpr fun u p hp => ?_⟩
  · exact (Walk.serrePathEquiv G v w).injective
      (h.eq_of_isReduced p.property.isTrail.isReduced_toSerrePath
          q.property.isTrail.isReduced_toSerrePath)
  · rw [← G.toSerrePath_serrePathToWalk p, h.isReduced_toSerrePath_iff, Walk.isPath_iff_nil,
      ← Walk.eq_nil_iff_nil] at hp
    rw [← G.toSerrePath_serrePathToWalk p, hp, Walk.toSerrePath_nil]

/-- The Serre graph of a simple graph is a tree exactly when the simple graph is. -/
theorem isTree_toSerreGraph_iff : G.toSerreGraph.IsTree ↔ G.IsTree := by
  rw [SerreGraph.isTree_iff, connected_toSerreGraph_iff, isAcyclic_toSerreGraph_iff,
    SimpleGraph.isTree_iff]

variable {G} in
/-- In a forest, a set of vertices that induces a preconnected subgraph is convex in the Serre
graph of the forest: it contains the vertices of every path between two of its members. -/
theorem IsAcyclic.isConvex_toSerreGraph (hG : G.IsAcyclic) {S : Set V}
    (hS : (G.induce S).Preconnected) : G.toSerreGraph.IsConvex S := by
  classical
  refine isConvex_iff.2 fun a ha b hb p hp e he ↦ ?_
  -- A walk from `a` to `b` inside `S` shortens to a path, which is the walk of `p`.
  obtain ⟨q, hq⟩ := reachable_induce_iff.1 (hS ⟨a, ha⟩ ⟨b, hb⟩)
  have hpath : (G.serrePathToWalk p).IsPath := by
    rwa [← hG.isReduced_toSerrePath_iff, toSerrePath_serrePathToWalk]
  have heq : G.serrePathToWalk p = q.bypass :=
    congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨_, hpath⟩ ⟨_, q.bypass_isPath⟩)
  rw [← darts_serrePathToWalk, heq] at he
  exact hq _ (q.support_bypass_subset_support (Walk.dart_fst_mem_support_of_mem_darts _ he))

variable {G} in
/-- In a tree, the convex sets of the Serre graph are the sets of vertices that induce a
preconnected subgraph. -/
theorem IsTree.isConvex_toSerreGraph_iff (hG : G.IsTree) {S : Set V} :
    G.toSerreGraph.IsConvex S ↔ (G.induce S).Preconnected := by
  refine ⟨fun hS a b ↦ ?_, hG.isAcyclic.isConvex_toSerreGraph⟩
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path a b
  refine reachable_induce_iff.2 ⟨p, fun v hv ↦ ?_⟩
  rw [← p.map_fst_darts_append, List.mem_append, List.mem_map, List.mem_singleton] at hv
  obtain ⟨d, hd, rfl⟩ | rfl := hv
  · exact hS.src_mem a.property b.property hp.isTrail.isReduced_toSerrePath (by simpa using hd)
  · exact b.property

/-- The automorphisms of a simple graph act on its Serre graph, through the vertices and the
darts. -/
def toSerreGraphAut : (G ≃g G) →* G.toSerreGraph.Aut where
  toFun φ :=
    { equivV := φ.toEquiv
      equivE := φ.dartEquiv
      map_src := fun _ => by
        rw [toSerreGraph_src, toSerreGraph_src, Iso.fst_dartEquiv_apply]
        -- `φ.toEquiv` acts on vertices as `φ`.
        rfl
      map_rev := fun _ => by
        rw [toSerreGraph_rev, toSerreGraph_rev, Iso.dartEquiv_apply, Iso.dartEquiv_apply,
          Hom.mapDart_symm] }
  map_one' := by
    have h : (1 : G ≃g G) = Iso.refl := RelIso.one_def
    refine SerreGraph.Iso.ext (fun v => ?_) fun e => ?_
    · rw [SerreGraph.Aut.one_equivV]
      exact RelIso.one_apply (r := G.Adj) v
    · rw [SerreGraph.Aut.one_equivE, h]
      exact DFunLike.congr_fun Iso.dartEquiv_refl e
  map_mul' φ ψ := by
    have h : φ * ψ = φ.comp ψ := RelIso.mul_def φ ψ
    refine SerreGraph.Iso.ext (fun v => ?_) fun e => ?_
    · rw [SerreGraph.Aut.mul_equivV]
      exact RelIso.mul_apply φ ψ v
    · rw [SerreGraph.Aut.mul_equivE, h]
      exact DFunLike.congr_fun (Iso.dartEquiv_comp ψ φ) e

@[simp] theorem toSerreGraphAut_equivV (φ : G ≃g G) :
    (G.toSerreGraphAut φ).equivV = φ.toEquiv := (rfl)

@[simp] theorem toSerreGraphAut_equivE_apply (φ : G ≃g G) (e : G.Dart) :
    (G.toSerreGraphAut φ).equivE e = φ.toHom.mapDart e :=
  Iso.dartEquiv_apply φ e

end SimpleGraph

namespace TauCeti.SerreGraph

/-- **A height criterion for acyclicity.** A Serre graph is acyclic if, for a height function on
its vertices with values in a linear order, every vertex is the source of at most one dart whose
target is not higher. -/
theorem isAcyclic_of_forall_src_eq_le_eq (Γ : SerreGraph) {α : Type*} [LinearOrder α]
    (height : Γ.V → α)
    (h : ∀ e e' : Γ.E, Γ.src e = Γ.src e' → height (Γ.tgt e) ≤ height (Γ.src e) →
      height (Γ.tgt e') ≤ height (Γ.src e') → e = e') : Γ.IsAcyclic := by
  -- A loop and its reverse would issue from the same vertex without going up.
  have hne (e : Γ.E) : Γ.src e ≠ Γ.tgt e := fun he =>
    Γ.rev_ne e (h _ _ (by simp [he]) (by simp [he]) (by simp [he]))
  -- The simple graph joining the two ends of each dart.
  let G := SimpleGraph.fromRel fun a b => ∃ e : Γ.E, Γ.src e = a ∧ Γ.tgt e = b
  have hadj {a b : Γ.V} : G.Adj a b ↔ ∃ e : Γ.E, Γ.src e = a ∧ Γ.tgt e = b := by
    refine ⟨fun ⟨_, hr⟩ => hr.elim id fun ⟨e, hb, ha⟩ => ⟨Γ.rev e, by simpa, by simpa⟩,
      fun ⟨e, ha, hb⟩ => ⟨ha ▸ hb ▸ hne e, .inl ⟨e, ha, hb⟩⟩⟩
  let φ : Γ.Hom G.toSerreGraph :=
    { mapV := id
      mapE := fun e => ⟨(Γ.src e, Γ.tgt e), hadj.mpr ⟨e, rfl, rfl⟩⟩
      map_src := fun _ => rfl
      map_rev := fun e => SimpleGraph.Dart.ext _ _ <| Prod.ext (by simp) (by simp) }
  refine IsAcyclic.comap φ (fun e e' hs he => ?_) <| G.isAcyclic_toSerreGraph_iff.mpr <|
    SimpleGraph.isAcyclic_of_forall_adj_le_eq height fun a b c hab hac hb hc => ?_
  · -- Two darts with the same ends: compare them, or their reverses, as darts not going up.
    have ht : Γ.tgt e = Γ.tgt e' := congrArg (fun d : G.Dart => d.snd) he
    rcases le_total (height (Γ.tgt e)) (height (Γ.src e)) with hle | hle
    · exact h e e' hs hle (by rwa [← hs, ← ht])
    · exact Γ.rev_injective (h _ _ (by simpa) (by simpa) (by simpa [← hs, ← ht]))
  · obtain ⟨e, rfl, rfl⟩ := hadj.mp hab
    obtain ⟨e', he', rfl⟩ := hadj.mp hac
    exact congrArg Γ.tgt (h e e' he'.symm hb (by rwa [he']))

/-- **Trees among Serre graphs and among simple graphs.** A Serre graph is a tree exactly when it
has no loop, a dart is determined by its two ends, and the simple support of its darts is a tree. -/
theorem isTree_iff_isTree_supportGraph_univ (Γ : SerreGraph) :
    Γ.IsTree ↔ (∀ e, Γ.src e ≠ Γ.tgt e) ∧
      (∀ e f, Γ.src e = Γ.src f → Γ.tgt e = Γ.tgt f → e = f) ∧
      (Γ.supportGraph Set.univ).IsTree := by
  -- Without loops and parallel darts, the graph is the Serre graph of its simple support.
  have key (h₁ : ∀ e, Γ.src e ≠ Γ.tgt e)
      (h₂ : ∀ e f, Γ.src e = Γ.src f → Γ.tgt e = Γ.tgt f → e = f) :
      Γ.IsTree ↔ (Γ.supportGraph Set.univ).IsTree := by
    let G := Γ.supportGraph Set.univ
    let f (e : Γ.E) : G.Dart :=
      ⟨(Γ.src e, Γ.tgt e), supportGraph_adj_src_tgt (Set.mem_univ e) (h₁ e)⟩
    have hf : Function.Bijective f := by
      refine ⟨fun e e' h => h₂ e e' (congrArg (·.fst) h) (congrArg (·.snd) h), fun d => ?_⟩
      obtain ⟨-, ⟨e, -, h, h'⟩ | ⟨e, -, h, h'⟩⟩ := (Γ.supportGraph_adj _ _ _).1 d.adj
      · exact ⟨e, SimpleGraph.Dart.ext _ _ (Prod.ext h h')⟩
      · exact ⟨Γ.rev e, SimpleGraph.Dart.ext _ _
          (Prod.ext (by simpa [f] using h') (by simpa [f] using h))⟩
    let φ : Γ.Iso G.toSerreGraph :=
      { equivV := Equiv.refl _
        equivE := Equiv.ofBijective f hf
        map_src := fun _ => rfl
        map_rev := fun e => SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [f]) (by simp [f])) }
    exact φ.isTree_iff.trans G.isTree_toSerreGraph_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h⟩ => (key h₁ h₂).2 h⟩
  have h₁ := h.isAcyclic.src_ne_tgt
  have h₂ := fun e f => h.isAcyclic.eq_of_src_eq_of_tgt_eq (e := e) (f := f)
  exact ⟨h₁, h₂, (key h₁ h₂).1 h⟩

end TauCeti.SerreGraph
