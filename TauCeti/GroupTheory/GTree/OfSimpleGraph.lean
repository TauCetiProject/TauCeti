/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
public import TauCeti.GroupTheory.GTree.Basic

/-!
# The `G`-tree of a group acting on a simple graph which is a tree

Graph automorphisms of a simple graph `Γ` act on its darts, and hence on its Serre graph
`SimpleGraph.toSerreGraph`. If `Γ` is a tree and a group `G` acts on it by graph automorphisms,
none of which exchanges two adjacent vertices, the Serre graph of `Γ` is therefore a `G`-tree,
`TauCeti.GTree.ofSimpleGraph`. This makes Bass–Serre theory available for trees which are
constructed as simple graphs, such as the tree of lattice classes of a plane over a field with a
discrete valuation.

## Main definitions

* `SimpleGraph.toSerreGraphAut`: graph automorphisms of `Γ` as automorphisms of its Serre graph.
* `TauCeti.GTree.ofSimpleGraph`: the `G`-tree of an action on a simple graph which is a tree.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.1 and §3.1.
-/

public section

universe u w

namespace SimpleGraph

variable {V : Type u} (Γ : SimpleGraph V)

/-- The automorphisms of a simple graph act on its Serre graph, through the vertices and the
darts. -/
@[expose] def toSerreGraphAut : (Γ ≃g Γ) →* Γ.toSerreGraph.Aut where
  toFun φ :=
    { equivV := φ.toEquiv
      equivE :=
        { toFun := φ.toHom.mapDart
          invFun := φ.symm.toHom.mapDart
          left_inv := fun e => Dart.ext _ _ (Prod.ext (by simp) (by simp))
          right_inv := fun e => Dart.ext _ _ (Prod.ext (by simp) (by simp)) }
      map_src := fun _ => rfl
      map_rev := fun _ => rfl }
  map_one' := TauCeti.SerreGraph.Iso.ext (fun _ => rfl) fun _ => rfl
  map_mul' _ _ := TauCeti.SerreGraph.Iso.ext (fun _ => rfl) fun _ => rfl

end SimpleGraph

namespace TauCeti.GTree

open _root_.MulAction

variable {V : Type u} {G : Type w} [Group G] (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
  (ρ : G →* (Γ ≃g Γ)) (hρ : ∀ g v w, Γ.Adj v w → ρ g v = w → ρ g w ≠ v)

/-- The `G`-tree of a group `G` acting by graph automorphisms on a simple graph which is a tree,
when no element of `G` exchanges two adjacent vertices. The body is exposed so that vertices and
darts of `Γ` are vertices and darts of the `G`-tree. -/
@[expose] def ofSimpleGraph : GTree.{u, u} G where
  toSerreGraph := Γ.toSerreGraph
  isTree := Γ.isTree_toSerreGraph_iff.2 hΓ
  action := Γ.toSerreGraphAut.comp ρ
  action_smul_ne_rev g e h :=
    hρ g e.fst e.snd e.adj (congrArg (fun d : Γ.Dart => d.fst) h)
      (congrArg (fun d : Γ.Dart => d.snd) h)

/-- The action on the vertices of `GTree.ofSimpleGraph` is the given one. -/
theorem ofSimpleGraph_smul_vertex (g : G) (v : (ofSimpleGraph Γ hΓ ρ hρ).V) :
    g • v = ρ g v :=
  (rfl)

/-- An element of `G` maps a dart `d` of `GTree.ofSimpleGraph` to `d'` exactly when it maps the
source and the target of `d` to those of `d'`. -/
theorem ofSimpleGraph_smul_dart_eq_iff (g : G) (d d' : (ofSimpleGraph Γ hΓ ρ hρ).E) :
    g • d = d' ↔ g • (ofSimpleGraph Γ hΓ ρ hρ).src d = (ofSimpleGraph Γ hΓ ρ hρ).src d' ∧
      g • (ofSimpleGraph Γ hΓ ρ hρ).tgt d = (ofSimpleGraph Γ hΓ ρ hρ).tgt d' :=
  (SimpleGraph.Dart.ext_iff _ _).trans Prod.ext_iff

end TauCeti.GTree
