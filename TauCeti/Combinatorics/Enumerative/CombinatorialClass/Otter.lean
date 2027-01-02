/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Sym2
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Tree
public import TauCeti.Combinatorics.SimpleGraph.Acyclic.Sum
public import TauCeti.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.EdgeSum
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Logic.Function.Fiber

/-!
# Otter's formula for unlabelled trees

Cutting a tree at an edge gives two trees, each with a root: the endpoint of the edge that it
contains. Conversely, two rooted trees are joined by an edge between their roots. Up to
isomorphism, the trees with a distinguished oriented edge are therefore the ordered pairs of rooted
trees, and the trees with a distinguished edge are the unordered pairs. With the dissymmetry theorem
this expresses the generating function `t` of the free trees through the generating function `T` of
the rooted trees: `t(x) = T(x) - (T(x)² - T(x²)) / 2`. The formula is stated multiplied by `2`, so
that it holds over every commutative ring.

## Main definitions

* `TauCeti.CombinatorialClass.prodRootedTreesEquiv`: ordered pairs of rooted trees are arc-rooted
  trees.
* `TauCeti.CombinatorialClass.sym2RootedTreesEquiv`: unordered pairs of rooted trees are edge-rooted
  trees.

## Main results

* `TauCeti.CombinatorialClass.ogf_arcRootedTrees`: the generating function of the arc-rooted trees
  is `T(x)²`.
* `TauCeti.CombinatorialClass.two_mul_ogf_edgeRootedTrees`: twice the generating function of the
  edge-rooted trees is `T(x)² + T(x²)`.
* `TauCeti.CombinatorialClass.two_mul_ogf_freeTrees`: Otter's formula
  `2 t(x) = 2 T(x) - T(x)² + T(x²)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, (57),
  p. 481.
* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Cambridge
  University Press, 1998, §4.1, (5), p. 279.
-/

public section

open SimpleGraph

namespace TauCeti

namespace CombinatorialClass

variable {V V' W W' : Type*} [Finite V] [Finite V'] [Finite W] [Finite W'] {G : SimpleGraph V}
  {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}

/-! ### Joining two rooted trees -/

/-- The arc-rooted tree given by the trees `G` and `H` joined by an edge from `v` to `w`. -/
private noncomputable def arcJoin (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    arcRootedTrees.Carrier :=
  arcRootedTrees.mk ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (.inl v) (.inr w) (hG.sum_sup_edge hH)
    (sup_edge_adj _ Sum.inl_ne_inr)

/-- The edge-rooted tree given by the trees `G` and `H` joined by an edge between `v` and `w`. -/
private noncomputable def edgeJoin (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    edgeRootedTrees.Carrier :=
  edgeRootedTrees.mk ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) s(.inl v, .inr w) (hG.sum_sup_edge hH)
    ((mem_edgeSet _).2 (sup_edge_adj _ Sum.inl_ne_inr))

private theorem arcJoin_eq_iff {hG : G.IsTree} {v : V} {hH : H.IsTree} {w : W} {hG' : G'.IsTree}
    {v' : V'} {hH' : H'.IsTree} {w' : W'} :
    arcJoin hG v hH w = arcJoin hG' v' hH' w' ↔
      rootedTrees.mk G v hG = rootedTrees.mk G' v' hG' ∧
        rootedTrees.mk H w hH = rootedTrees.mk H' w' hH' := by
  simp only [arcJoin, arcRootedTrees.mk_eq_mk_iff, rootedTrees.mk_eq_mk_iff]
  exact exists_iso_sum_sup_edge_iff hG.connected.preconnected hG'.connected.preconnected

/-- Reversing the joining edge exchanges the two trees. -/
private theorem arcRootedTrees_mk_symm_eq_arcJoin {hG : G.IsTree} {v : V} {hH : H.IsTree} {w : W}
    (h : ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).Adj (.inr w) (.inl v)) :
    arcRootedTrees.mk ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (.inr w) (.inl v) (hG.sum_sup_edge hH) h =
      arcJoin hH w hG v := by
  refine arcRootedTrees.mk_eq_mk_iff.2 ?_
  rw [edge_comm (.inl w : W ⊕ V) (.inr v)]
  -- `Iso.sumComm` exchanges `.inl` and `.inr` by definition, as the type of the witness requires
  exact ⟨Iso.sumComm.supEdge (.inl v) (.inr w), Iso.supEdge_apply .., Iso.supEdge_apply ..⟩

private theorem edgeJoin_eq_iff {hG : G.IsTree} {v : V} {hH : H.IsTree} {w : W} {hG' : G'.IsTree}
    {v' : V'} {hH' : H'.IsTree} {w' : W'} :
    edgeJoin hG v hH w = edgeJoin hG' v' hH' w' ↔
      s(rootedTrees.mk G v hG, rootedTrees.mk H w hH) =
        s(rootedTrees.mk G' v' hG', rootedTrees.mk H' w' hH') := by
  rw [Sym2.eq_iff, ← arcJoin_eq_iff, ← arcJoin_eq_iff,
    ← arcRootedTrees_mk_symm_eq_arcJoin (sup_edge_adj (G' ⊕g H') Sum.inl_ne_inr).symm]
  simp only [edgeJoin, arcJoin]
  exact edgeRootedTrees.mk_eq_mk_iff_arcRootedTrees_mk_eq _ _

/-! ### Pairs of rooted trees -/

/-- A tree on some `Fin n` with a root, before passing to isomorphism classes. -/
private structure RootedTreeRep where
  /-- The number of vertices. -/
  n : ℕ
  /-- The tree. -/
  graph : SimpleGraph (Fin n)
  isTree : graph.IsTree
  /-- The root. -/
  root : Fin n

/-- The isomorphism class of a representative. -/
private noncomputable def RootedTreeRep.toRootedTree (r : RootedTreeRep) : rootedTrees.Carrier :=
  rootedTrees.mk r.graph r.root r.isTree

private theorem RootedTreeRep.toRootedTree_surjective :
    Function.Surjective RootedTreeRep.toRootedTree := fun t ↦ by
  obtain ⟨n, ⟨⟨G, v⟩, hG⟩, rfl⟩ := rootedTrees.exists_mk_eq t
  exact ⟨⟨n, G, hG, v⟩, by rw [toRootedTree]⟩

/-- The ordered pair of the classes of two representatives. -/
private noncomputable def repPair (r : RootedTreeRep × RootedTreeRep) :
    (rootedTrees.prod rootedTrees).Carrier :=
  (r.1.toRootedTree, r.2.toRootedTree)

private theorem repPair_surjective : Function.Surjective repPair :=
  -- `repPair` is by definition the product map of `toRootedTree` with itself
  RootedTreeRep.toRootedTree_surjective.prodMap RootedTreeRep.toRootedTree_surjective

/-- The unordered pair of the classes of two representatives. -/
private noncomputable def repSym2 (r : RootedTreeRep × RootedTreeRep) : rootedTrees.sym2.Carrier :=
  s(r.1.toRootedTree, r.2.toRootedTree)

private theorem repSym2_surjective : Function.Surjective repSym2 :=
  -- `repSym2 r` is by definition the unordered pair of the components of `repPair r`
  Sym2.mk_surjective.comp repPair_surjective

/-- Two representatives joined by an edge, oriented from the first root to the second. -/
private noncomputable def repArcJoin (r : RootedTreeRep × RootedTreeRep) : arcRootedTrees.Carrier :=
  arcJoin r.1.isTree r.1.root r.2.isTree r.2.root

/-- Two representatives joined by an edge between their roots. -/
private noncomputable def repEdgeJoin (r : RootedTreeRep × RootedTreeRep) :
    edgeRootedTrees.Carrier :=
  edgeJoin r.1.isTree r.1.root r.2.isTree r.2.root

private theorem repArcJoin_eq_arcJoin_iff {r : RootedTreeRep × RootedTreeRep} {hG : G.IsTree}
    {v : V} {hH : H.IsTree} {w : W} :
    repArcJoin r = arcJoin hG v hH w ↔
      repPair r = (rootedTrees.mk G v hG, rootedTrees.mk H w hH) := by
  rw [repArcJoin, repPair, RootedTreeRep.toRootedTree, RootedTreeRep.toRootedTree]
  exact arcJoin_eq_iff.trans Prod.mk_inj.symm

private theorem repEdgeJoin_eq_edgeJoin_iff {r : RootedTreeRep × RootedTreeRep} {hG : G.IsTree}
    {v : V} {hH : H.IsTree} {w : W} :
    repEdgeJoin r = edgeJoin hG v hH w ↔
      repSym2 r = s(rootedTrees.mk G v hG, rootedTrees.mk H w hH) := by
  rw [repEdgeJoin, repSym2, RootedTreeRep.toRootedTree, RootedTreeRep.toRootedTree]
  exact edgeJoin_eq_iff

private theorem repArcJoin_surjective : Function.Surjective repArcJoin := fun t ↦ by
  obtain ⟨n, ⟨⟨G, a, b⟩, hG, hab⟩, rfl⟩ := arcRootedTrees.exists_mk_eq t
  obtain ⟨S, ha, hb, hS, hS', φ, hφ⟩ := hG.exists_iso_sum_sup_edge hab
  obtain ⟨r, hr⟩ := repPair_surjective (rootedTrees.mk _ ⟨a, ha⟩ hS, rootedTrees.mk _ ⟨b, hb⟩ hS')
  refine ⟨r, (repArcJoin_eq_arcJoin_iff.2 hr).trans ?_⟩
  rw [arcJoin, arcRootedTrees.mk_eq_mk_iff]
  exact ⟨φ, by simp [hφ], by simp [hφ]⟩

private theorem repEdgeJoin_surjective : Function.Surjective repEdgeJoin := fun t ↦ by
  obtain ⟨n, ⟨⟨G, x⟩, hG, hx⟩, rfl⟩ := edgeRootedTrees.exists_mk_eq t
  induction x with | _ a b
  obtain ⟨r, hr⟩ := repArcJoin_surjective (arcRootedTrees.mk G a b hG (G.mem_edgeSet.1 hx))
  rw [repArcJoin, arcJoin] at hr
  refine ⟨r, ?_⟩
  rw [repEdgeJoin, edgeJoin]
  exact (edgeRootedTrees.mk_eq_mk_iff_arcRootedTrees_mk_eq _ _).2 (.inl hr)

private theorem repArcJoin_eq_iff (r s : RootedTreeRep × RootedTreeRep) :
    repArcJoin r = repArcJoin s ↔ repPair r = repPair s :=
  -- `repArcJoin s` and `repPair s` are given by the components of `s` by definition
  repArcJoin_eq_arcJoin_iff

private theorem repEdgeJoin_eq_iff (r s : RootedTreeRep × RootedTreeRep) :
    repEdgeJoin r = repEdgeJoin s ↔ repSym2 r = repSym2 s :=
  -- `repEdgeJoin s` and `repSym2 s` are given by the components of `s` by definition
  repEdgeJoin_eq_edgeJoin_iff

/-- **Ordered pairs of rooted trees are arc-rooted trees**: join the two trees by an edge, oriented
from the first root to the second. -/
noncomputable def prodRootedTreesEquiv :
    (rootedTrees.prod rootedTrees).Carrier ≃ arcRootedTrees.Carrier :=
  .ofBijective _ <| repPair_surjective.bijective_extend_of_same_fibers repArcJoin_surjective
    repArcJoin_eq_iff (repArcJoin ∘ Function.surjInv repPair_surjective)

/-- `prodRootedTreesEquiv` joins two trees `G` and `H` by an edge from the root of `G` to the root
of `H`. -/
@[simp]
theorem prodRootedTreesEquiv_mk (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    prodRootedTreesEquiv (rootedTrees.mk G v hG, rootedTrees.mk H w hH) =
      arcRootedTrees.mk ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (.inl v) (.inr w) (hG.sum_sup_edge hH)
        (sup_edge_adj _ Sum.inl_ne_inr) := by
  obtain ⟨r, hr⟩ := repPair_surjective (rootedTrees.mk G v hG, rootedTrees.mk H w hH)
  have hf : Function.FactorsThrough repArcJoin repPair := fun {r s} ↦ (repArcJoin_eq_iff r s).2
  rw [← hr, prodRootedTreesEquiv, Equiv.ofBijective_apply, hf.extend_apply,
    repArcJoin_eq_arcJoin_iff.2 hr, arcJoin]

/-- `prodRootedTreesEquiv` preserves the size. -/
@[simp]
theorem size_prodRootedTreesEquiv (p : (rootedTrees.prod rootedTrees).Carrier) :
    arcRootedTrees.size (prodRootedTreesEquiv p) = (rootedTrees.prod rootedTrees).size p := by
  obtain ⟨r, rfl⟩ := repPair_surjective p
  simp [repPair, RootedTreeRep.toRootedTree]

/-- **Unordered pairs of rooted trees are edge-rooted trees**: join the two trees by an edge between
their roots. -/
noncomputable def sym2RootedTreesEquiv : rootedTrees.sym2.Carrier ≃ edgeRootedTrees.Carrier :=
  .ofBijective _ <| repSym2_surjective.bijective_extend_of_same_fibers repEdgeJoin_surjective
    repEdgeJoin_eq_iff (repEdgeJoin ∘ Function.surjInv repSym2_surjective)

/-- `sym2RootedTreesEquiv` joins two trees `G` and `H` by an edge between their roots. -/
@[simp]
theorem sym2RootedTreesEquiv_mk (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    sym2RootedTreesEquiv s(rootedTrees.mk G v hG, rootedTrees.mk H w hH) =
      edgeRootedTrees.mk ((G ⊕g H) ⊔ edge (.inl v) (.inr w))
        s(.inl v, .inr w) (hG.sum_sup_edge hH)
        ((mem_edgeSet _).2 (sup_edge_adj _ Sum.inl_ne_inr)) := by
  obtain ⟨r, hr⟩ := repSym2_surjective s(rootedTrees.mk G v hG, rootedTrees.mk H w hH)
  have hf : Function.FactorsThrough repEdgeJoin repSym2 := fun {r s} ↦ (repEdgeJoin_eq_iff r s).2
  rw [← hr, sym2RootedTreesEquiv, Equiv.ofBijective_apply, hf.extend_apply,
    repEdgeJoin_eq_edgeJoin_iff.2 hr, edgeJoin]

/-- `sym2RootedTreesEquiv` preserves the size. -/
@[simp]
theorem size_sym2RootedTreesEquiv (z : rootedTrees.sym2.Carrier) :
    edgeRootedTrees.size (sym2RootedTreesEquiv z) = rootedTrees.sym2.size z := by
  obtain ⟨r, rfl⟩ := repSym2_surjective z
  rw [repSym2, RootedTreeRep.toRootedTree, RootedTreeRep.toRootedTree, sym2RootedTreesEquiv_mk,
    size_sym2_mk]
  simp

/-! ### The generating functions -/

/-- The generating function of the arc-rooted trees is the square of that of the rooted trees, over
any semiring. -/
theorem ogf_arcRootedTrees (R : Type*) [Semiring R] :
    arcRootedTrees.ogf R = rootedTrees.ogf R ^ 2 := by
  rw [sq, ← ogf_prod R finiteSizes_rootedTrees finiteSizes_rootedTrees]
  exact (ogf_congr prodRootedTreesEquiv size_prodRootedTreesEquiv R).symm

/-- Twice the generating function of the edge-rooted trees is `T(x)² + T(x²)`, for `T` the
generating function of the rooted trees, over any commutative ring. -/
theorem two_mul_ogf_edgeRootedTrees (R : Type*) [CommRing R] :
    2 * edgeRootedTrees.ogf R =
      rootedTrees.ogf R ^ 2 + (rootedTrees.ogf R).subst (PowerSeries.X ^ 2 : PowerSeries R) := by
  rw [← ogf_congr sym2RootedTreesEquiv size_sym2RootedTreesEquiv R]
  exact (two_mul_ogf_sym2 R finiteSizes_rootedTrees).2

/-- **Otter's formula**: the class of free trees has finite sizes, and its generating function `t`
satisfies `2 t(x) = 2 T(x) - T(x)² + T(x²)`, for `T` the generating function of the rooted trees,
over any commutative ring. -/
theorem two_mul_ogf_freeTrees (R : Type*) [CommRing R] :
    freeTrees.FiniteSizes ∧
      2 * freeTrees.ogf R = 2 * rootedTrees.ogf R - rootedTrees.ogf R ^ 2 +
        (rootedTrees.ogf R).subst (PowerSeries.X ^ 2 : PowerSeries R) := by
  refine ⟨finiteSizes_freeTrees, ?_⟩
  linear_combination two_mul_ogf_edgeRootedTrees R -
    2 * ogf_rootedTrees_add_ogf_edgeRootedTrees R - 2 * ogf_arcRootedTrees R

end CombinatorialClass

end TauCeti
