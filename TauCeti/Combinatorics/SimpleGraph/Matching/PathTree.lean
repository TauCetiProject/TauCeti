/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.DisjointUnion
public import TauCeti.Combinatorics.SimpleGraph.PathTree.RootDeletion

/-!
# Godsil's identity for the path tree

The ratio of the matching polynomial of a graph to that of its vertex deletion equals the
corresponding ratio for its path tree and the deletion of the root. We state the identity
as a polynomial equality after cross multiplication, so it applies without restrictions on
evaluation points or on the connectedness of the graph.

The proof follows Godsil, *Algebraic matching theory*, Theorem 2.2, and Spielman,
*Spectral Graph Theory*, Lecture 26 (2018), Theorem 26.5.1.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u : V}

private abbrev branch (w : G.neighborSet u) :=
  (G.induce ({u}ᶜ : Set V)).pathTree ⟨w.val, G.neighborSet_subset_compl u w.property⟩

private abbrev branchRoot (w : G.neighborSet u) :=
  (G.induce ({u}ᶜ : Set V)).pathTreeRoot ⟨w.val, G.neighborSet_subset_compl u w.property⟩

private theorem matchingPolynomial_pathTree_induce_branchRoot [Finite V] (w : G.neighborSet u) :
    (((G.pathTree u).induce ({G.pathTreeRoot u}ᶜ : Set (Σ v, G.Path u v))).induce
        {G.pathTreeRootDeletionIso u ⟨w, branchRoot w⟩}ᶜ).matchingPolynomial =
      ((branch w).induce {branchRoot w}ᶜ).matchingPolynomial *
        ∏ᶠ v : {v : G.neighborSet u // v ≠ w}, (branch v.val).matchingPolynomial := by
  classical
  have := Fintype.ofFinite V
  let e := G.pathTreeRootDeletionIso u
  have he : e '' {⟨w, branchRoot w⟩}ᶜ = {e ⟨w, branchRoot w⟩}ᶜ := by
    rw [image_compl_eq e.bijective, image_singleton]
  have hbij := he ▸ e.injective.injOn.bijOn_image
  rw [← (e.induce hbij).matchingPolynomial_eq]
  exact matchingPolynomial_induce_compl_singleton_iSup_map_sigmaMk branch w (branchRoot w)

/-- Godsil's path-tree identity. If `T` is the path tree of `G` at `u` and `r` is its root,
then `μ(G - u) μ(T) = μ(G) μ(T - r)`. -/
theorem matchingPolynomial_induce_mul_pathTree [Finite V] (G : SimpleGraph V) (u : V) :
    (G.induce ({u}ᶜ : Set V)).matchingPolynomial * (G.pathTree u).matchingPolynomial =
      G.matchingPolynomial *
        ((G.pathTree u).induce
          ({G.pathTreeRoot u}ᶜ : Set (Σ v, G.Path u v))).matchingPolynomial := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    classical
    have := Fintype.ofFinite V
    let T := G.pathTree u
    let r := G.pathTreeRoot u
    let e := G.pathTreeRootDeletionIso u
    let m (w : G.neighborSet u) := (branch w).matchingPolynomial
    have hlt : Nat.card ({u}ᶜ : Set V) < n := by
      rw [← hn, Nat.card_coe_set_eq]
      exact Set.ncard_lt_card (by simp)
    -- The root-deleted tree is the disjoint union of all the branches.
    have hroot : (T.induce ({r}ᶜ : Set (Σ v, G.Path u v))).matchingPolynomial = ∏ w, m w :=
      e.matchingPolynomial_eq.symm.trans (matchingPolynomial_iSup_map_sigmaMk branch)
    rw [G.matchingPolynomial_eq_X_mul_sub_sum_induce u,
      T.matchingPolynomial_eq_X_mul_sub_sum_induce r,
      ← (G.pathTreeRootNeighborEquiv u).sum_comp, hroot, mul_sub, sub_mul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · -- Each summand removes the root of just one branch.
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hw : (⟨(G.pathTreeRootNeighborEquiv u w).val,
          T.neighborSet_subset_compl r (G.pathTreeRootNeighborEquiv u w).property⟩ :
          ({r}ᶜ : Set (Σ v, G.Path u v))) = e ⟨w, branchRoot w⟩ :=
        Subtype.ext (G.pathTreeRootNeighborEquiv_apply_val u w)
      have hbranch := ih _ hlt (G.induce ({u}ᶜ : Set V))
        ⟨w.val, G.neighborSet_subset_compl u w.property⟩ rfl
      rw [hw, matchingPolynomial_pathTree_induce_branchRoot, finprod_eq_prod_of_fintype,
        Fintype.prod_eq_mul_prod_subtype_ne m w, ← mul_assoc, ← mul_assoc, hbranch]

end SimpleGraph
