/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathTree.MatchingPolynomial
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Godsil's divisibility theorem for the path tree

For a connected finite graph `G`, the matching polynomial of `G` divides that of its path
tree at any vertex `u` (`SimpleGraph.matchingPolynomial_dvd_pathTree`). Thus every root,
with its multiplicity, can be studied in the path tree. For a disconnected graph the same
conclusion holds for the component of `u`, which is all that paths from `u` can see. An
isolated root in a graph with at least two vertices shows why the distinction matters.

Following Spielman, we first compare the graphs after deleting `u` and the path-tree root.
Each component left in the original component of `u` contains a neighbour of `u`. We pair it
with the branch at one such neighbour and remove both. This uses distinct branches even when
several neighbours lie in the same component. Godsil's identity then restores the roots.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, Theorem 2.2.
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), Theorem 26.5.2.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Finite V] (G : SimpleGraph V) (u : V)

/-- In a set of nonroot paths containing the whole branch at `w`, the matching polynomial
of that branch splits off as a factor. -/
private theorem matchingPolynomial_induce_eq_mul_branch (w : G.neighborSet u)
    {B : Set (Σ v, G.Path u v)} (hr : G.pathTreeRoot u ∉ B)
    (hw : {p : Σ v, G.Path u v | p.2.val.snd = w.val} ⊆ B) :
    ((G.pathTree u).induce B).matchingPolynomial =
      ((G.induce ({u}ᶜ : Set V)).pathTree
        ⟨w, G.neighborSet_subset_compl u w.property⟩).matchingPolynomial *
      ((G.pathTree u).induce (B \ {p | p.2.val.snd = w.val})).matchingPolynomial := by
  classical
  have := Fintype.ofFinite V
  have hcross : ∀ a ∈ {p : Σ v, G.Path u v | p.2.val.snd = w.val},
      ∀ b ∈ B \ {p | p.2.val.snd = w.val}, ¬(G.pathTree u).Adj a b := by
    intro a ha b hb hab
    have hne := Set.subset_compl_singleton_iff.mpr hr
    exact hb.2 ((snd_eq_of_pathTree_adj hab (hne (hw ha)) (hne hb.1)).symm.trans ha)
  rw [(G.pathTree u).matchingPolynomial_induce_eq_mul_induce_sdiff hw hcross,
    matchingPolynomial_congr (G.pathTreePrependEmbedding u w).isoInduceRange,
    range_pathTreePrependEmbedding]

/-- Pair the components in `A` with distinct branches in `B`. We only require `B` to contain
all branches starting through `A`: unused branches can stay behind. -/
private theorem matchingPolynomial_induce_dvd_branches
    (hdiv : ∀ w, ((G.induce ({u}ᶜ : Set V)).induce
        ((G.induce ({u}ᶜ : Set V)).connectedComponentMk w).supp).matchingPolynomial ∣
      ((G.induce ({u}ᶜ : Set V)).pathTree w).matchingPolynomial)
    (A : Set V) (B : Set (Σ v, G.Path u v))
    (hA : A ⊆ (G.connectedComponentMk u).supp \ {u})
    (hclosed : ∀ ⦃x y⦄, G.Adj x y → x ∈ A → y ≠ u → y ∈ A)
    (hr : G.pathTreeRoot u ∉ B) (hB : ∀ p : Σ v, G.Path u v, p.2.val.snd ∈ A → p ∈ B) :
    (G.induce A).matchingPolynomial ∣ ((G.pathTree u).induce B).matchingPolynomial := by
  induction A using WellFoundedLT.induction generalizing B with
  | ind A ih =>
  obtain rfl | ⟨x, hx⟩ := A.eq_empty_or_nonempty
  · simp
  -- A walk to `u` must leave `A` directly through `u`.
  have hxu := (ConnectedComponent.mem_supp_connectedComponentMk_iff.mp (hA hx).1).symm
  obtain ⟨d, -, hd, hd'⟩ := hxu.some.exists_boundary_dart A hx (fun hu ↦ (hA hu).2 rfl)
  have he : d.snd = u := by_contra fun h ↦ hd' (hclosed d.adj hd h)
  let w : G.neighborSet u := ⟨d.fst, he ▸ d.adj.symm⟩
  let v : ({u}ᶜ : Set V) := ⟨w, G.neighborSet_subset_compl u w.property⟩
  let c := (G.induce ({u}ᶜ : Set V)).connectedComponentMk v
  let C := Subtype.val '' c.supp
  have hCA : C ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact (ConnectedComponent.mem_supp_connectedComponentMk_iff.mp hy).imp_of_adj
      (p := fun z ↦ z.val ∈ A) (fun _ z h hz ↦ hclosed (induce_adj.mp h) hz z.property) hd
  have hwC : w.val ∈ C := Set.mem_image_of_mem _ ((c.mem_supp_iff v).mpr rfl)
  have hcross : ∀ a ∈ C, ∀ b ∈ A \ C, ¬G.Adj a b := fun _ ha _ hb hab ↦
    hb.2 (ConnectedComponent.mem_image_val_supp_of_adj ha hab (hA hb.1).2)
  rw [G.matchingPolynomial_induce_eq_mul_induce_sdiff hCA hcross,
    G.matchingPolynomial_induce_eq_mul_branch u w hr (fun p hp ↦ hB p (hp ▸ hd))]
  refine mul_dvd_mul ?_ (ih (A \ C) (hCA.sdiff_ssubset_of_nonempty ⟨_, hwC⟩) _
    (Set.sdiff_subset.trans hA) ?_ (fun h ↦ hr h.1) ?_)
  · simpa only [matchingPolynomial_induce_induce] using hdiv v
  · exact fun _ _ h hx hy ↦ ⟨hclosed h hx.1 hy, fun hC ↦ hcross _ hC _ hx h.symm⟩
  · exact fun p hp ↦ ⟨hB p hp.1, fun he ↦ hp.2 (he.symm ▸ hwC)⟩

/-- For any finite graph, the matching polynomial of the component of `u` divides the
matching polynomial of the path tree rooted at `u`, in `ℤ[X]`. -/
theorem matchingPolynomial_induce_supp_dvd_pathTree :
    (G.induce (G.connectedComponentMk u).supp).matchingPolynomial ∣
      (G.pathTree u).matchingPolynomial := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  have hlt : Nat.card ({u}ᶜ : Set V) < n :=
    hn ▸ Finite.card_subtype_lt (x := u) (by simp)
  let c := G.connectedComponentMk u
  have hu : u ∈ c.supp := (c.mem_supp_iff u).mpr rfl
  obtain ⟨q, hq⟩ := G.matchingPolynomial_induce_dvd_branches u
    (fun w ↦ ih _ hlt (G.induce ({u}ᶜ : Set V)) w rfl)
    (c.supp \ {u}) {G.pathTreeRoot u}ᶜ subset_rfl
    (fun _ _ h hx hy ↦ ⟨c.mem_supp_of_adj_mem_supp hx.1 h, hy⟩) (by simp)
    (by rintro _ hp rfl; exact hp.2 (G.snd_pathTreeRoot u))
  -- The components outside `c` contribute the same factor before and after deleting `u`.
  have hrest : ({u}ᶜ : Set V) \ (c.supp \ {u}) = Set.univ \ c.supp := by
    rw [Set.compl_eq_univ_sdiff]
    exact sdiff_sdiff_sdiff_cancel_right (Set.singleton_subset_iff.mpr hu)
  have hG := G.matchingPolynomial_induce_eq_mul_induce_sdiff (Set.subset_univ c.supp)
    (fun _ ha _ hb hab ↦ hb.2 (c.mem_supp_of_adj_mem_supp ha hab))
  rw [matchingPolynomial_congr (induceUnivIso G)] at hG
  have hdel := G.matchingPolynomial_induce_eq_mul_induce_sdiff
    (s := {u}ᶜ) (t := c.supp \ {u}) (fun _ hx ↦ hx.2)
    (fun _ ha _ hb hab ↦ hb.2 ⟨c.mem_supp_of_adj_mem_supp ha.1 hab, hb.1⟩)
  refine ⟨q, mul_left_cancel₀ (G.induce ({u}ᶜ : Set V)).monic_matchingPolynomial.ne_zero ?_⟩
  rw [G.matchingPolynomial_induce_mul_pathTree, hq, hG, hdel, hrest]
  ac_rfl

/-- **Godsil's divisibility theorem.** For a connected finite graph `G` and any vertex `u`,
`μ(G)` divides `μ(T(G,u))` in `ℤ[X]`. The root supplies nonemptiness. -/
theorem matchingPolynomial_dvd_pathTree (hG : G.Preconnected) (u : V) :
    G.matchingPolynomial ∣ (G.pathTree u).matchingPolynomial := by
  have hs : (G.connectedComponentMk u).supp = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ConnectedComponent.mem_supp_connectedComponentMk_iff.mpr (hG u x)
  have h := G.matchingPolynomial_induce_supp_dvd_pathTree u
  rwa [hs, matchingPolynomial_congr (induceUnivIso G)] at h

variable {G u} in
/-- At an isolated vertex of a graph with at least two vertices, the path tree has just one
vertex, so its matching polynomial is not divisible by that of the whole graph. -/
theorem IsIsolated.not_matchingPolynomial_dvd_pathTree [Nontrivial V] (hu : G.IsIsolated u) :
    ¬G.matchingPolynomial ∣ (G.pathTree u).matchingPolynomial := by
  have : Subsingleton (Σ v, G.Path u v) := subsingleton_of_forall_eq (G.pathTreeRoot u) fun p ↦
    eq_pathTreeRoot_iff.mpr (Walk.nil_of_isIsolated_of_mem_support hu p.2.val.start_mem_support)
  apply G.monic_matchingPolynomial.not_dvd_of_natDegree_lt
    (G.pathTree u).monic_matchingPolynomial.ne_zero
  rw [natDegree_matchingPolynomial, natDegree_matchingPolynomial]
  exact (Finite.card_le_one_iff_subsingleton.mpr this).trans_lt Finite.one_lt_card

end SimpleGraph
