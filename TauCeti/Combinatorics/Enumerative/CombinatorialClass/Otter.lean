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
public import TauCeti.Combinatorics.SimpleGraph.EdgeSum
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.Maps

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
  mkArcRootedTree ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (hG.sum_sup_edge hH) (.inl v) (.inr w)
    (sum_sup_edge_adj_inl_inr G H v w)

/-- The edge-rooted tree given by the trees `G` and `H` joined by an edge between `v` and `w`. -/
private noncomputable def edgeJoin (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    edgeRootedTrees.Carrier :=
  mkEdgeRootedTree ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (hG.sum_sup_edge hH) s(.inl v, .inr w)
    ((mem_edgeSet _).2 (sum_sup_edge_adj_inl_inr G H v w))

private theorem arcJoin_eq_iff {hG : G.IsTree} {v : V} {hH : H.IsTree} {w : W} {hG' : G'.IsTree}
    {v' : V'} {hH' : H'.IsTree} {w' : W'} :
    arcJoin hG v hH w = arcJoin hG' v' hH' w' ↔
      mkRootedTree G hG v = mkRootedTree G' hG' v' ∧
        mkRootedTree H hH w = mkRootedTree H' hH' w' := by
  simp only [arcJoin, mkArcRootedTree_eq_iff, mkRootedTree_eq_iff]
  exact exists_iso_sum_sup_edge_iff hG.connected.preconnected hG'.connected.preconnected

/-- Reversing the joining edge exchanges the two trees. -/
private theorem mkArcRootedTree_symm_eq_arcJoin {hG : G.IsTree} {v : V} {hH : H.IsTree} {w : W}
    (h : ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).Adj (.inr w) (.inl v)) :
    mkArcRootedTree ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (hG.sum_sup_edge hH) (.inr w) (.inl v) h =
      arcJoin hH w hG v := by
  refine mkArcRootedTree_eq_iff.2 ?_
  rw [edge_comm (.inl w : W ⊕ V) (.inr v)]
  -- `Iso.sumComm` exchanges `.inl` and `.inr` by definition, as the type of the witness requires
  exact ⟨Iso.sumComm.supEdge (.inl v) (.inr w), Iso.supEdge_apply .., Iso.supEdge_apply ..⟩

private theorem edgeJoin_eq_iff {hG : G.IsTree} {v : V} {hH : H.IsTree} {w : W} {hG' : G'.IsTree}
    {v' : V'} {hH' : H'.IsTree} {w' : W'} :
    edgeJoin hG v hH w = edgeJoin hG' v' hH' w' ↔
      s(mkRootedTree G hG v, mkRootedTree H hH w) =
        s(mkRootedTree G' hG' v', mkRootedTree H' hH' w') := by
  rw [Sym2.eq_iff, ← arcJoin_eq_iff, ← arcJoin_eq_iff,
    ← mkArcRootedTree_symm_eq_arcJoin (sum_sup_edge_adj_inl_inr G' H' v' w').symm]
  simp only [edgeJoin, arcJoin]
  exact mkEdgeRootedTree_eq_iff_mkArcRootedTree_eq _ _

/-! ### Pairs of rooted trees -/

private theorem exists_arcJoin (p : (rootedTrees.prod rootedTrees).Carrier) :
    ∃ (u : arcRootedTrees.Carrier) (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      (hG : G.IsTree) (hH : H.IsTree) (v : Fin n) (w : Fin m),
        p = (mkRootedTree G hG v, mkRootedTree H hH w) ∧ u = arcJoin hG v hH w := by
  obtain ⟨n, G, hG, v, h⟩ := exists_mkRootedTree_eq p.1
  obtain ⟨m, H, hH, w, h'⟩ := exists_mkRootedTree_eq p.2
  exact ⟨_, n, m, G, H, hG, hH, v, w, Prod.ext h.symm h'.symm, rfl⟩

private theorem exists_edgeJoin (z : rootedTrees.sym2.Carrier) :
    ∃ (u : edgeRootedTrees.Carrier) (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      (hG : G.IsTree) (hH : H.IsTree) (v : Fin n) (w : Fin m),
        z = s(mkRootedTree G hG v, mkRootedTree H hH w) ∧ u = edgeJoin hG v hH w := by
  obtain ⟨p, rfl⟩ := Sym2.mk_surjective z
  obtain ⟨-, n, m, G, H, hG, hH, v, w, rfl, -⟩ := exists_arcJoin p
  exact ⟨_, n, m, G, H, hG, hH, v, w, rfl, rfl⟩

private theorem choose_exists_arcJoin (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    (exists_arcJoin (mkRootedTree G hG v, mkRootedTree H hH w)).choose = arcJoin hG v hH w := by
  obtain ⟨_, _, _, _, _, _, _, _, hp, hu⟩ :=
    (exists_arcJoin (mkRootedTree G hG v, mkRootedTree H hH w)).choose_spec
  rw [hu, arcJoin_eq_iff.2 (Prod.ext_iff.1 hp)]

private theorem choose_exists_edgeJoin (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    (exists_edgeJoin s(mkRootedTree G hG v, mkRootedTree H hH w)).choose = edgeJoin hG v hH w := by
  obtain ⟨_, _, _, _, _, _, _, _, hp, hu⟩ :=
    (exists_edgeJoin s(mkRootedTree G hG v, mkRootedTree H hH w)).choose_spec
  rw [hu, edgeJoin_eq_iff.2 hp]

/-- **Ordered pairs of rooted trees are arc-rooted trees**: join the two trees by an edge, oriented
from the first root to the second. -/
noncomputable def prodRootedTreesEquiv :
    (rootedTrees.prod rootedTrees).Carrier ≃ arcRootedTrees.Carrier :=
  .ofBijective (fun p ↦ (exists_arcJoin p).choose) <| by
    refine ⟨fun p q h ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨-, _, _, _, _, _, _, _, _, rfl, -⟩ := exists_arcJoin p
      obtain ⟨-, _, _, _, _, _, _, _, _, rfl, -⟩ := exists_arcJoin q
      simp only [choose_exists_arcJoin, arcJoin_eq_iff] at h
      exact Prod.ext h.1 h.2
    · obtain ⟨n, G, hG, a, b, hab, rfl⟩ := exists_mkArcRootedTree_eq t
      obtain ⟨S, ha, hb, hS, hS', φ, hφ⟩ := hG.exists_iso_sum_sup_edge hab
      refine ⟨(mkRootedTree _ hS ⟨a, ha⟩, mkRootedTree _ hS' ⟨b, hb⟩),
        (choose_exists_arcJoin ..).trans ?_⟩
      rw [arcJoin, mkArcRootedTree_eq_iff]
      exact ⟨φ, by simp [hφ], by simp [hφ]⟩

/-- `prodRootedTreesEquiv` joins two trees `G` and `H` by an edge from the root of `G` to the root
of `H`. -/
@[simp]
theorem prodRootedTreesEquiv_mk (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    prodRootedTreesEquiv (mkRootedTree G hG v, mkRootedTree H hH w) =
      mkArcRootedTree ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (hG.sum_sup_edge hH) (.inl v) (.inr w)
        (sum_sup_edge_adj_inl_inr G H v w) := by
  -- `Equiv.ofBijective` applies the given function by definition
  exact (choose_exists_arcJoin hG v hH w).trans (by rw [arcJoin])

/-- `prodRootedTreesEquiv` preserves the size. -/
@[simp]
theorem size_prodRootedTreesEquiv (p : (rootedTrees.prod rootedTrees).Carrier) :
    arcRootedTrees.size (prodRootedTreesEquiv p) = (rootedTrees.prod rootedTrees).size p := by
  obtain ⟨-, _, _, _, _, _, _, _, _, rfl, -⟩ := exists_arcJoin p
  simp

/-- **Unordered pairs of rooted trees are edge-rooted trees**: join the two trees by an edge between
their roots. -/
noncomputable def sym2RootedTreesEquiv : rootedTrees.sym2.Carrier ≃ edgeRootedTrees.Carrier :=
  .ofBijective (fun z ↦ (exists_edgeJoin z).choose) <| by
    refine ⟨fun p q h ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨-, _, _, _, _, _, _, _, _, rfl, -⟩ := exists_edgeJoin p
      obtain ⟨-, _, _, _, _, _, _, _, _, rfl, -⟩ := exists_edgeJoin q
      simp only [choose_exists_edgeJoin] at h
      exact edgeJoin_eq_iff.1 h
    · obtain ⟨n, G, hG, x, hx, rfl⟩ := exists_mkEdgeRootedTree_eq t
      induction x with | _ a b
      obtain ⟨S, ha, hb, hS, hS', φ, hφ⟩ := hG.exists_iso_sum_sup_edge (G.mem_edgeSet.1 hx)
      refine ⟨s(mkRootedTree _ hS ⟨a, ha⟩, mkRootedTree _ hS' ⟨b, hb⟩),
        (choose_exists_edgeJoin ..).trans ?_⟩
      rw [edgeJoin, mkEdgeRootedTree_eq_iff]
      exact ⟨φ, by simp [hφ]⟩

/-- `sym2RootedTreesEquiv` joins two trees `G` and `H` by an edge between their roots. -/
@[simp]
theorem sym2RootedTreesEquiv_mk (hG : G.IsTree) (v : V) (hH : H.IsTree) (w : W) :
    sym2RootedTreesEquiv s(mkRootedTree G hG v, mkRootedTree H hH w) =
      mkEdgeRootedTree ((G ⊕g H) ⊔ edge (.inl v) (.inr w)) (hG.sum_sup_edge hH)
        s(.inl v, .inr w) ((mem_edgeSet _).2 (sum_sup_edge_adj_inl_inr G H v w)) := by
  -- `Equiv.ofBijective` applies the given function by definition
  exact (choose_exists_edgeJoin hG v hH w).trans (by rw [edgeJoin])

/-- `sym2RootedTreesEquiv` preserves the size. -/
@[simp]
theorem size_sym2RootedTreesEquiv (z : rootedTrees.sym2.Carrier) :
    edgeRootedTrees.size (sym2RootedTreesEquiv z) = rootedTrees.sym2.size z := by
  obtain ⟨-, _, _, _, _, _, _, _, _, rfl, -⟩ := exists_edgeJoin z
  rw [sym2RootedTreesEquiv_mk, size_sym2_mk]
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
