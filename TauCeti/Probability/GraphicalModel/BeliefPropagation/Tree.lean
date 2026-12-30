/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Probability.GraphicalModel.Factorization
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Belief propagation on trees

Unnormalized pairwise graphical models, parallel sum-product belief propagation, and exactness of
vertex beliefs, edge beliefs, and message stabilization on a finite tree after diameter-many steps.

## Main definitions

* `TauCeti.GraphicalModel.edgePot`, `TauCeti.GraphicalModel.pairwiseLaw`: symmetrized edge
  potential and unnormalized pairwise law on `G` (with defining equations `edgePot_def`,
  `pairwiseLaw_def`).
* `TauCeti.GraphicalModel.bpStep`, `TauCeti.GraphicalModel.belief`,
  `TauCeti.GraphicalModel.edgeBelief`: unnormalized sum-product update and vertex/edge beliefs
  (with defining equations `bpStep_apply`, `belief_def`, `edgeBelief_def`).

## Main statements

* `TauCeti.GraphicalModel.factorizes_pairwiseLaw`,
  `TauCeti.GraphicalModel.isGlobalMarkov_pairwiseLaw`: pairwise laws factorize and are Markov.
* `TauCeti.GraphicalModel.belief_bpStep_iterate_eq_margin`: exactness and stabilization of
  `bpStep` after `t ≥ G.diam` steps on any finite tree.

## References

* M. Mézard and A. Montanari, *Information, Physics, and Computation*, Oxford University Press,
  2009, Chapter 14, Theorem 14.2.
* M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Foundations and Trends in Machine Learning 1 (2008), Section 4.1.
-/

public section
noncomputable section

open Finset SimpleGraph
open scoped NNReal
namespace TauCeti.GraphicalModel

/-! ### Pairwise models and belief propagation -/

section PairwiseDefs
variable {V : Type*} {X : V → Type*}

/-- The symmetrized edge potential `φ u v a b * φ v u b a`. -/
def edgePot (φ : (u v : V) → X u → X v → ℝ≥0) (u v : V) (a : X u) (b : X v) : ℝ≥0 :=
  φ u v a b * φ v u b a

/-- The defining formula of `edgePot`. -/
theorem edgePot_def (φ : (u v : V) → X u → X v → ℝ≥0) (u v : V) (a : X u) (b : X v) :
    edgePot φ u v a b = φ u v a b * φ v u b a := (rfl)

/-- The edge potential is symmetric under exchanging `(u, a)` and `(v, b)`. -/
theorem edgePot_symm (φ : (u v : V) → X u → X v → ℝ≥0) (u v : V) (a : X u) (b : X v) :
    edgePot φ v u b a = edgePot φ u v a b := mul_comm _ _

variable [Fintype V]

/-- The unnormalized pairwise law on `G`:
`∏ v, ψ v (x v) * ∏ u, ∏ v ∈ G.neighborFinset u, φ u v (x u) (x v)`. -/
def pairwiseLaw (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (x : ∀ v, X v) : ℝ≥0 :=
  (∏ v, ψ v (x v)) * ∏ u, ∏ v ∈ G.neighborFinset u, φ u v (x u) (x v)

/-- The defining formula of `pairwiseLaw`. -/
theorem pairwiseLaw_def (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (x : ∀ v, X v) :
    pairwiseLaw G ψ φ x =
      (∏ v, ψ v (x v)) * ∏ u, ∏ v ∈ G.neighborFinset u, φ u v (x u) (x v) := (rfl)

/-- Every pairwise law factorizes over the complete sets of `G`. -/
theorem factorizes_pairwiseLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) :
    G.Factorizes (pairwiseLaw G ψ φ) := by
  classical
  refine (factorizes_prod univ (f := fun v x => ψ v (x v)) fun v _ =>
    factorizes_of_isClique (C := {v}) (by simp) fun _ _ h => by rw [h v (by simp)]).mul
    (factorizes_prod univ (f := fun u x => ∏ v ∈ G.neighborFinset u, φ u v (x u) (x v)) fun u _ =>
      factorizes_prod (G.neighborFinset u) (f := fun v x => φ u v (x u) (x v)) fun v hv =>
        factorizes_of_isClique (C := {u, v}) (fun a ha b hb hab => ?_)
          fun _ _ h => by rw [h u (by simp), h v (by simp)])
  have huv := (mem_neighborFinset G u v).1 hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, huv, huv.symm, absurd rfl hab]

/-- Every pairwise law is globally Markov for `G`. -/
theorem isGlobalMarkov_pairwiseLaw [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) : G.IsGlobalMarkov (pairwiseLaw G ψ φ) :=
  (factorizes_pairwiseLaw G ψ φ).isGlobalMarkov

/-- One parallel step of the sum-product (belief propagation) update with unnormalized messages. -/
def bpStep [DecidableEq V] [∀ v, Fintype (X v)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0) :
    (u v : V) → X v → ℝ≥0 :=
  fun u v b => ∑ a, ψ u a * edgePot φ u v a b * ∏ w ∈ (G.neighborFinset u).erase v, m w u a

/-- The defining formula of `bpStep` at a directed pair `(u, v)` and state `b`. -/
theorem bpStep_apply [DecidableEq V] [∀ v, Fintype (X v)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0)
    (u v : V) (b : X v) :
    bpStep G ψ φ m u v b =
      ∑ a, ψ u a * edgePot φ u v a b * ∏ w ∈ (G.neighborFinset u).erase v, m w u a := (rfl)

/-- The vertex belief at `v`: `ψ v a * ∏ u ∈ G.neighborFinset v, m u v a`. -/
def belief (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (m : (u v : V) → X v → ℝ≥0) (v : V) (a : X v) : ℝ≥0 :=
  ψ v a * ∏ u ∈ G.neighborFinset v, m u v a

/-- The defining formula of `belief`. -/
theorem belief_def (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (m : (u v : V) → X v → ℝ≥0) (v : V) (a : X v) :
    belief G ψ m v a = ψ v a * ∏ u ∈ G.neighborFinset v, m u v a := (rfl)

/-- The pairwise belief on the edge `uv`. -/
def edgeBelief [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0) (u v : V) (a : X u)
    (b : X v) : ℝ≥0 :=
  ψ u a * ψ v b * edgePot φ u v a b * (∏ w ∈ (G.neighborFinset u).erase v, m w u a) *
    ∏ w ∈ (G.neighborFinset v).erase u, m w v b

/-- The defining formula of `edgeBelief`. -/
theorem edgeBelief_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0)
    (u v : V) (a : X u) (b : X v) :
    edgeBelief G ψ φ m u v a b =
      ψ u a * ψ v b * edgePot φ u v a b * (∏ w ∈ (G.neighborFinset u).erase v, m w u a) *
        ∏ w ∈ (G.neighborFinset v).erase u, m w v b := (rfl)

/-- The edge belief is symmetric under exchanging `(u, a)` and `(v, b)`. -/
theorem edgeBelief_symm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0)
    (u v : V) (a : X u) (b : X v) :
    edgeBelief G ψ φ m v u b a = edgeBelief G ψ φ m u v a b := by
  simp only [edgeBelief_def, edgePot_symm]; ring
end PairwiseDefs

/-! ### Exactness of sum-product belief propagation on trees -/

section TreeBPExact
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def branchHeight (G : SimpleGraph V) (u v : V) : ℕ :=
  1 + (G.edgeSide u v).sup (G.dist u)

private theorem branchHeight_le_diam (hT : G.IsTree) {u v : V} (huv : G.Adj u v) :
    branchHeight G u v ≤ G.diam := by
  have := hT.connected.nonempty
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup _ ⟨u, self_mem_edgeSide G u v⟩ (G.dist u)
  rw [branchHeight, add_comm, hmax, ← (hT.isAcyclic.mem_edgeSide_iff_dist_eq huv).1 hz]
  exact G.dist_le_diam (connected_iff_ediam_ne_top.1 hT.connected)

variable [DecidableEq V] [DecidableRel G.Adj]

private theorem branchHeight_lt_of_mem_erase (hG : G.IsAcyclic) {u v w : V}
    (hw : w ∈ (G.neighborFinset u).erase v) : branchHeight G w u + 1 ≤ branchHeight G u v := by
  have hwu : G.Adj w u := ((mem_neighborFinset G u w).1 (mem_of_mem_erase hw)).symm
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup (G.edgeSide w u)
    ⟨w, self_mem_edgeSide G w u⟩ (G.dist w)
  have hdist := ((hG.mem_edgeSide_iff_dist_eq hwu).1 hz).symm
  have hle : G.dist u z ≤ (G.edgeSide u v).sup (G.dist u) := Finset.le_sup (f := G.dist u)
    (mem_of_mem_erase (hG.biUnion_edgeSide_erase_neighborFinset u v ▸ mem_biUnion.2 ⟨w, hw, hz⟩))
  rw [branchHeight, branchHeight, hmax]; omega

variable {X : V → Type*}

private theorem bpStep_iterate_eq_of_branchHeight_le [∀ v, Fintype (X v)] (hG : G.IsAcyclic)
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0)
    (m₁ m₀ : (u v : V) → X v → ℝ≥0) {u v : V} {s t : ℕ}
    (hs : branchHeight G u v ≤ s) (ht : branchHeight G u v ≤ t) :
    (bpStep G ψ φ)^[s] m₁ u v = (bpStep G ψ φ)^[t] m₀ u v := by
  suffices ∀ (k : ℕ) (u v : V) {s t : ℕ}, branchHeight G u v ≤ k → k ≤ s → k ≤ t →
      (bpStep G ψ φ)^[s] m₁ u v = (bpStep G ψ φ)^[t] m₀ u v from
    this (branchHeight G u v) u v le_rfl hs ht
  intro k; induction k with
  | zero => intro _ _ _ _ hh; simp only [branchHeight] at hh; omega
  | succ k ih =>
    intro u v s t hh hs ht
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    funext b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bpStep_apply, bpStep_apply]
    refine sum_congr rfl fun a _ => congrArg _ (prod_congr rfl fun w hw => congrFun
      (ih w u (by have := branchHeight_lt_of_mem_erase hG hw; omega) (by omega) (by omega)) a)

private def subWeight (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (S : Finset V) (x : ∀ v, X v) : ℝ≥0 :=
  (∏ v ∈ S, ψ v (x v)) * ∏ a ∈ S, ∏ b ∈ G.neighborFinset a ∩ S, φ a b (x a) (x b)

private theorem branch_edge_prod (φ : (u v : V) → X u → X v → ℝ≥0) {u v : V}
    (hbr : G.IsBridge s(u, v)) (huv : G.Adj u v) {S : Finset V}
    (hsub : insert v (G.edgeSide u v) ⊆ S) (x : ∀ v, X v) :
    (∏ a ∈ G.edgeSide u v, ∏ b ∈ G.neighborFinset a ∩ S, φ a b (x a) (x b)) =
      φ u v (x u) (x v) *
        ∏ a ∈ G.edgeSide u v, ∏ b ∈ G.neighborFinset a ∩ G.edgeSide u v, φ a b (x a) (x b) := by
  have huT := self_mem_edgeSide G u v
  have hTsub : G.edgeSide u v ⊆ S := (subset_insert v _).trans hsub
  have hnb_u : G.neighborFinset u ∩ S = insert v (G.neighborFinset u ∩ G.edgeSide u v) := by
    ext z; simp only [mem_inter, mem_neighborFinset, mem_insert]
    exact ⟨fun ⟨huz, _⟩ => if h : z ∈ G.edgeSide u v then Or.inr ⟨huz, h⟩ else
        Or.inl (huz.eq_of_mem_edgeSide_of_notMem huT h).right,
      by rintro (rfl | ⟨huz, hzT⟩); exacts [⟨huv, hsub (mem_insert_self _ _)⟩, ⟨huz, hTsub hzT⟩]⟩
  rw [← mul_prod_erase (G.edgeSide u v) _ huT, ← mul_prod_erase (G.edgeSide u v) _ huT, hnb_u,
    prod_insert (by simp [hbr.notMem_edgeSide]), mul_assoc]
  congr 2; refine prod_congr rfl fun a ha => prod_congr ?_ fun _ _ => rfl
  obtain ⟨hau, haT⟩ := mem_erase.1 ha; ext z; simp only [mem_inter, mem_neighborFinset]
  exact ⟨fun ⟨haz, _⟩ => ⟨haz, by_contra fun hz =>
      hau (haz.eq_of_mem_edgeSide_of_notMem haT hz).left⟩,
    fun ⟨haz, hzT⟩ => ⟨haz, hTsub hzT⟩⟩

section SubWeight
variable (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0)

private theorem dependsOn_subWeight (S : Finset V) :
    DependsOn (subWeight G ψ φ S) (S : Set V) := fun _ _ hxy =>
  congrArg₂ (· * ·) (prod_congr rfl fun v hv => by rw [hxy v (mem_coe.2 hv)])
    (prod_congr rfl fun a ha => prod_congr rfl fun b hb => by
      rw [hxy a (mem_coe.2 ha), hxy b (mem_coe.2 (mem_inter.1 hb).right)])

private theorem subWeight_star_split (hG : G.IsAcyclic) (r : V) {N : Finset V}
    (hN : N ⊆ G.neighborFinset r) (x : ∀ v, X v) :
    subWeight G ψ φ (insert r (N.biUnion fun w => G.edgeSide w r)) x =
      ψ r (x r) * ∏ w ∈ N, (edgePot φ w r (x w) (x r) * subWeight G ψ φ (G.edgeSide w r) x) := by
  have hdisjN := (hG.pairwiseDisjoint_edgeSide_neighborFinset r).subset fun w hw => hN hw
  have hrM : r ∉ N.biUnion (fun w => G.edgeSide w r) := by
    simpa using fun w hw => (isAcyclic_iff_forall_adj_isBridge.mp hG
      ((mem_neighborFinset G r w).1 (hN hw)).symm).notMem_edgeSide
  have hnb_r : G.neighborFinset r ∩ insert r (N.biUnion fun w => G.edgeSide w r) = N := by
    ext z; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_biUnion]
    exact ⟨by rintro ⟨hrz, rfl | ⟨w, hw, hzw⟩⟩; · exact absurd rfl hrz.ne
              have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG
                ((mem_neighborFinset G r w).1 (hN hw)).symm
              exact (hrz.symm.eq_of_mem_edgeSide_of_notMem hzw hbr.notMem_edgeSide).left ▸ hw,
      fun hz => ⟨(mem_neighborFinset G r z).1 (hN hz),
        Or.inr ⟨z, hz, self_mem_edgeSide G z r⟩⟩⟩
  rw [subWeight, prod_insert hrM, prod_insert hrM, prod_biUnion hdisjN, prod_biUnion hdisjN, hnb_r,
    prod_congr rfl fun w hw => branch_edge_prod φ (isAcyclic_iff_forall_adj_isBridge.mp hG
        ((mem_neighborFinset G r w).1 (hN hw)).symm) ((mem_neighborFinset G r w).1 (hN hw)).symm
      (insert_subset (mem_insert_self r _) fun z hz =>
        mem_insert_of_mem (mem_biUnion.2 ⟨w, hw, hz⟩)) x]
  simp_rw [subWeight, edgePot_def, prod_mul_distrib]; ring

private theorem pairwiseLaw_edge_split (hpre : G.Preconnected) {u v : V}
    (hbr : G.IsBridge s(u, v)) (x : ∀ v, X v) :
    pairwiseLaw G ψ φ x = edgePot φ u v (x u) (x v) * subWeight G ψ φ (G.edgeSide u v) x *
      subWeight G ψ φ (G.edgeSide v u) x := by
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hpre u v)
  have hbr' : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hdisj := hbr.disjoint_edgeSide
  have hunion : G.edgeSide u v ∪ G.edgeSide v u = univ := by
    rw [← hbr.compl_edgeSide hpre]; exact Finset.union_compl _
  have h1 := branch_edge_prod φ hbr huv (subset_univ _) x
  have h2 := branch_edge_prod φ hbr' huv.symm (subset_univ _) x
  simp only [inter_univ] at h1 h2
  rw [pairwiseLaw_def, ← hunion, prod_union hdisj, prod_union hdisj, h1, h2, subWeight, subWeight,
    edgePot_def]; ring
end SubWeight

section BranchMsg
variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0)

private def branchMsg (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (x₀ : ∀ v, X v) (u v : V) (b : X v) : ℝ≥0 :=
  margin (fun y => edgePot φ u v (y u) b * subWeight G ψ φ (G.edgeSide u v) y)
    (G.edgeSide u v)ᶜ x₀

private theorem sum_subWeight_star_erase (hG : G.IsAcyclic) (x₀ : ∀ v, X v) (r : V) {N : Finset V}
    (hN : N ⊆ G.neighborFinset r) (a : X r) :
    margin (subWeight G ψ φ (insert r (N.biUnion fun w => G.edgeSide w r)))
      (N.biUnion fun w => G.edgeSide w r)ᶜ (Function.update x₀ r a) =
      ψ r a * ∏ w ∈ N, branchMsg G ψ φ x₀ w r a := by
  have hdisjN := (hG.pairwiseDisjoint_edgeSide_neighborFinset r).subset fun w hw => hN hw
  have hrM : r ∉ N.biUnion (fun w => G.edgeSide w r) := by
    simpa using fun w hw => (isAcyclic_iff_forall_adj_isBridge.mp hG
      ((mem_neighborFinset G r w).1 (hN hw)).symm).notMem_edgeSide
  have hdep : ∀ w ∈ N, DependsOn (fun y => edgePot φ w r (y w) a *
      subWeight G ψ φ (G.edgeSide w r) y) (G.edgeSide w r : Set V) :=
    fun w _ _ _ hyz => by
      dsimp only; rw [hyz w (mem_coe.2 (self_mem_edgeSide G w r)), dependsOn_subWeight ψ φ _ hyz]
  have hsplit : margin (subWeight G ψ φ (insert r (N.biUnion fun w => G.edgeSide w r)))
      (N.biUnion fun w => G.edgeSide w r)ᶜ (Function.update x₀ r a) =
      ψ r a * margin (fun y => ∏ w ∈ N, (edgePot φ w r (y w) a *
        subWeight G ψ φ (G.edgeSide w r) y))
        (N.biUnion fun w => G.edgeSide w r)ᶜ (Function.update x₀ r a) := by
    simp only [margin_def, mul_sum]
    exact sum_congr rfl fun y hy => by
      rw [subWeight_star_split ψ φ hG r hN y,
        show y r = a by simpa using (mem_filter.1 hy).right r (mem_compl.2 hrM)]
  rw [hsplit, margin_compl_biUnion_prod hdisjN hdep]
  exact congrArg _ (prod_congr rfl fun w hw =>
    margin_eq_of_dependsOn_compl (by simpa using hdep w hw) _ x₀)

private theorem sum_subWeight_branch_erase (hG : G.IsAcyclic) (x₀ : ∀ v, X v) (u v : V)
    (a : X u) :
    margin (subWeight G ψ φ (G.edgeSide u v)) ((G.edgeSide u v).erase u)ᶜ
      (Function.update x₀ u a) =
      ψ u a * ∏ w ∈ (G.neighborFinset u).erase v, branchMsg G ψ φ x₀ w u a := by
  simpa [hG.biUnion_edgeSide_erase_neighborFinset u v,
    insert_erase (self_mem_edgeSide G u v)] using
    sum_subWeight_star_erase ψ φ hG x₀ u (erase_subset v _) a

private theorem branchMsg_eq_bpStep (hG : G.IsAcyclic) (x₀ : ∀ v, X v) (u v : V) (b : X v) :
    branchMsg G ψ φ x₀ u v b = ∑ a, ψ u a * edgePot φ u v a b *
      ∏ w ∈ (G.neighborFinset u).erase v, branchMsg G ψ φ x₀ w u a := by
  have hu : u ∈ ((G.edgeSide u v).erase u)ᶜ := by simp
  have hcompl : (((G.edgeSide u v).erase u)ᶜ).erase u = (G.edgeSide u v)ᶜ := by
    ext z; simp only [mem_erase, mem_compl]; by_cases h : z = u <;> simp [h]
  rw [branchMsg, ← hcompl, margin_erase hu]
  refine sum_congr rfl fun a _ => ?_
  have hterm : margin (fun y => edgePot φ u v (y u) b * subWeight G ψ φ (G.edgeSide u v) y)
      ((G.edgeSide u v).erase u)ᶜ (Function.update x₀ u a) =
      edgePot φ u v a b * margin (subWeight G ψ φ (G.edgeSide u v))
        ((G.edgeSide u v).erase u)ᶜ (Function.update x₀ u a) := by
    simp only [margin_def, mul_sum]
    exact sum_congr rfl fun y hy => by
      rw [show y u = a by simpa using (mem_filter.1 hy).right u hu]
  rw [hterm, sum_subWeight_branch_erase ψ φ hG x₀ u v a]; ring

private theorem bpStep_iterate_eq_branchMsg (hG : G.IsAcyclic) (x₀ : ∀ v, X v)
    (m₀ : (u v : V) → X v → ℝ≥0) {u v : V} {t : ℕ} (ht : branchHeight G u v ≤ t) :
    (bpStep G ψ φ)^[t] m₀ u v = branchMsg G ψ φ x₀ u v := by
  suffices ∀ (k : ℕ) (u v : V) {t : ℕ}, branchHeight G u v ≤ k → k ≤ t →
      (bpStep G ψ φ)^[t] m₀ u v = branchMsg G ψ φ x₀ u v from
    this (branchHeight G u v) u v le_rfl ht
  intro k; induction k with
  | zero => intro _ _ _ hh; simp only [branchHeight] at hh; omega
  | succ k ih =>
    intro u v t hh ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    funext b; rw [Function.iterate_succ_apply', bpStep_apply, branchMsg_eq_bpStep ψ φ hG x₀ u v b]
    refine sum_congr rfl fun a _ => congrArg _ (prod_congr rfl fun w hw => congrFun
      (ih w u (by have := branchHeight_lt_of_mem_erase hG hw; omega) (by omega)) a)

private theorem belief_eq_margin_of_eq_branchMsg (hT : G.IsTree) (m : (u v : V) → X v → ℝ≥0)
    (x : ∀ v, X v) (hm : ∀ u v, G.Adj u v → m u v = branchMsg G ψ φ x u v) (v : V) :
    belief G ψ m v (x v) = margin (pairwiseLaw G ψ φ) {v} x := by
  have hs := sum_subWeight_star_erase ψ φ hT.isAcyclic x v (subset_refl _) (x v)
  rw [Function.update_eq_self, hT.biUnion_edgeSide_neighborFinset v, insert_erase (mem_univ v),
    compl_erase, compl_univ, insert_empty_eq] at hs
  have hpw : pairwiseLaw G ψ φ = subWeight G ψ φ univ := funext fun y => by
    simp [pairwiseLaw_def, subWeight]
  rw [hpw, hs, belief_def]
  exact congrArg _ (prod_congr rfl fun u hu =>
    congrFun (hm u v ((mem_neighborFinset G v u).1 hu).symm) (x v))

private theorem edgeBelief_eq_margin_of_eq_branchMsg (hT : G.IsTree) (m : (u v : V) → X v → ℝ≥0)
    (x : ∀ v, X v) (hm : ∀ a b, G.Adj a b → m a b = branchMsg G ψ φ x a b) {u v : V}
    (huv : G.Adj u v) :
    edgeBelief G ψ φ m u v (x u) (x v) = margin (pairwiseLaw G ψ φ) {u, v} x := by
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hd := hbr.disjoint_edgeSide
  have hU : ((G.edgeSide u v).erase u ∪ (G.edgeSide v u).erase v)ᶜ = {u, v} := by
    ext z; simp only [mem_compl, mem_union, mem_erase, mem_insert, mem_singleton, not_or]
    have hcomp := hbr.compl_edgeSide hT.connected.preconnected
    by_cases hz : z ∈ G.edgeSide u v
    · have hzv : z ≠ v := fun h => hbr.notMem_edgeSide (h ▸ hz)
      have hzvu : z ∉ G.edgeSide v u := fun h => Finset.disjoint_left.1 hd hz h
      simp [hz, hzv, hzvu]
    · have hzvu : z ∈ G.edgeSide v u := hcomp ▸ mem_compl.2 hz
      have hzu : z ≠ u := fun h => hz (h ▸ self_mem_edgeSide G u v)
      simp [hz, hzu, hzvu]
  have hterm : margin (pairwiseLaw G ψ φ) {u, v} x = edgePot φ u v (x u) (x v) *
      margin (fun y => subWeight G ψ φ (G.edgeSide u v) y * subWeight G ψ φ (G.edgeSide v u) y)
        ((G.edgeSide u v).erase u ∪ (G.edgeSide v u).erase v)ᶜ x := by
    rw [hU, margin_def, margin_def, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have hy' := (mem_filter.1 hy).right
    rw [pairwiseLaw_edge_split ψ φ hT.connected.preconnected hbr y,
      hy' u (by simp), hy' v (by simp), mul_assoc]
  have hs := fun {a b : V} =>
    Function.update_eq_self a x ▸ sum_subWeight_branch_erase ψ φ hT.isAcyclic x a b (x a)
  rw [hterm, margin_compl_union_mul (hd.mono (erase_subset _ _) (erase_subset _ _))
      ((dependsOn_subWeight ψ φ _).mono (Set.disjoint_left.1 (disjoint_coe.2
        (hd.mono_right (erase_subset _ _)))))
      ((dependsOn_subWeight ψ φ _).mono (Set.disjoint_right.1 (disjoint_coe.2
        (hd.mono_left (erase_subset _ _))))) x,
    hs, hs, edgeBelief_def,
    prod_congr rfl fun w hw =>
      congrFun (hm w u ((mem_neighborFinset G u w).1 (mem_of_mem_erase hw)).symm) (x u),
    prod_congr rfl fun w hw =>
      congrFun (hm w v ((mem_neighborFinset G v w).1 (mem_of_mem_erase hw)).symm) (x v)]; ring
end BranchMsg

/-- **Exactness of sum-product belief propagation on finite trees.** On a finite tree `G` of
diameter `G.diam`, for any nonnegative vertex potentials `ψ`, ordered edge factors `φ`, initial
messages `m₀`, and step count `t ≥ G.diam`:
1. every vertex belief equals the corresponding vertex margin of `pairwiseLaw G ψ φ`;
2. every edge belief on an adjacent pair equals the corresponding edge margin;
3. messages along edges are independent of both `s ≥ G.diam` and the initial messages `m₁`. -/
theorem belief_bpStep_iterate_eq_margin [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (hT : G.IsTree) (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0)
    (m₀ : (u v : V) → X v → ℝ≥0) {t : ℕ} (ht : G.diam ≤ t) :
    (∀ v x, belief G ψ ((bpStep G ψ φ)^[t] m₀) v (x v) = margin (pairwiseLaw G ψ φ) {v} x) ∧
      (∀ u v, G.Adj u v → ∀ x, edgeBelief G ψ φ ((bpStep G ψ φ)^[t] m₀) u v (x u) (x v) =
        margin (pairwiseLaw G ψ φ) {u, v} x) ∧
      ∀ (m₁ : (u v : V) → X v → ℝ≥0) (s : ℕ), G.diam ≤ s → ∀ u v, G.Adj u v →
        (bpStep G ψ φ)^[s] m₁ u v = (bpStep G ψ φ)^[t] m₀ u v := by
  have hm : ∀ (x : ∀ v, X v) (u v : V), G.Adj u v →
      (bpStep G ψ φ)^[t] m₀ u v = branchMsg G ψ φ x u v := fun x u v huv =>
    bpStep_iterate_eq_branchMsg ψ φ hT.isAcyclic x m₀ ((branchHeight_le_diam hT huv).trans ht)
  exact ⟨fun v x => belief_eq_margin_of_eq_branchMsg ψ φ hT _ x (hm x) v,
    fun u v huv x => edgeBelief_eq_margin_of_eq_branchMsg ψ φ hT _ x (hm x) huv,
    fun m₁ s hs u v huv => bpStep_iterate_eq_of_branchHeight_le hT.isAcyclic ψ φ m₁ m₀
      ((branchHeight_le_diam hT huv).trans hs) ((branchHeight_le_diam hT huv).trans ht)⟩
end TreeBPExact

/-! ### Concrete checks and sharpness examples -/

section Checks
/-- Sharpness of `G.diam ≤ t` in `belief_bpStep_iterate_eq_margin`: on `pathGraph 3` (diameter `2`),
after `t = 1` step the belief at `0` is `(4, 10)` while the margin is `(18, 48)`, whereas at
`t = 2` they agree. -/
example :
    let G := pathGraph 3
    let ψ : Fin 3 → Bool → ℝ≥0 := fun _ a => if a = false then 1 else 2
    let φ : Fin 3 → Fin 3 → Bool → Bool → ℝ≥0 := fun u v a b =>
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then (if a = b then 2 else 1) else 1
    let m₀ : Fin 3 → Fin 3 → Bool → ℝ≥0 := fun _ _ _ => 1
    let x0 : Fin 3 → Bool := fun _ => false
    G.diam = 2 ∧ belief G ψ ((bpStep G ψ φ)^[1] m₀) 0 false = 4 ∧
      belief G ψ ((bpStep G ψ φ)^[1] m₀) 0 true = 10 ∧ margin (pairwiseLaw G ψ φ) {0} x0 = 18 ∧
      belief G ψ ((bpStep G ψ φ)^[1] m₀) 0 (x0 0) ≠ margin (pairwiseLaw G ψ φ) {0} x0 ∧
      belief G ψ ((bpStep G ψ φ)^[2] m₀) 0 (x0 0) = margin (pairwiseLaw G ψ φ) {0} x0 := by
  intro G ψ φ m₀ x0
  have hN : G.neighborFinset 0 = {1} ∧ (G.neighborFinset 1).erase 0 = {2} := by decide
  have hb1f : belief G ψ ((bpStep G ψ φ)^[1] m₀) 0 false = 4 := by
    simp [belief_def, bpStep_apply, edgePot_def, hN.left, ψ, φ, m₀]; norm_num
  have hb2 : belief G ψ ((bpStep G ψ φ)^[2] m₀) 0 (x0 0) = margin (pairwiseLaw G ψ φ) {0} x0 :=
    (belief_bpStep_iterate_eq_margin (isTree_pathGraph_add_one 2) ψ φ m₀
      (by simp)).left 0 x0
  have hm0 : margin (pairwiseLaw G ψ φ) {0} x0 = 18 := hb2.symm.trans (by
    simp [Function.iterate_succ_apply', belief_def, bpStep_apply, edgePot_def,
      hN.left, hN.right, ψ, φ, m₀, x0]
    norm_num)
  refine ⟨by simp [G], hb1f,
    by simp [belief_def, bpStep_apply, edgePot_def, hN.left, ψ, φ, m₀]; norm_num, hm0,
    by rw [hm0]; dsimp [x0]; rw [hb1f]; norm_num, hb2⟩

/-- One-vertex tree (`G.diam = 0`, `t = 0`): belief at `0` equals `ψ 0` and the margin. -/
example (ψ : Fin 1 → Bool → ℝ≥0) (φ : Fin 1 → Fin 1 → Bool → Bool → ℝ≥0)
    (m₀ : Fin 1 → Fin 1 → Bool → ℝ≥0) (x : Fin 1 → Bool) :
    let G : SimpleGraph (Fin 1) := ⊥
    G.diam = 0 ∧ belief G ψ ((bpStep G ψ φ)^[0] m₀) 0 (x 0) = ψ 0 (x 0) ∧
      belief G ψ ((bpStep G ψ φ)^[0] m₀) 0 (x 0) = margin (pairwiseLaw G ψ φ) {0} x := by
  intro G
  exact ⟨by simp [G], by simp [G, belief_def],
    (belief_bpStep_iterate_eq_margin IsTree.of_subsingleton ψ φ m₀ (by simp [G])).left 0 x⟩

/-- Zero edge potentials are handled without division: if `φ 0 1 ≡ 0` on `pathGraph 3`, then
`pairwiseLaw` and every vertex belief after two steps vanish identically. -/
example (ψ : Fin 3 → Bool → ℝ≥0) (m₀ : Fin 3 → Fin 3 → Bool → ℝ≥0) (v : Fin 3) (x : Fin 3 → Bool) :
    let G := pathGraph 3
    let φ : Fin 3 → Fin 3 → Bool → Bool → ℝ≥0 := fun u w _ _ => if u = 0 ∧ w = 1 then 0 else 1
    pairwiseLaw G ψ φ x = 0 ∧ belief G ψ ((bpStep G ψ φ)^[2] m₀) v (x v) = 0 := by
  intro G φ
  have hpw : ∀ y, pairwiseLaw G ψ φ y = 0 := fun y => by
    rw [pairwiseLaw_def, mul_eq_zero]
    exact Or.inr (Finset.prod_eq_zero (mem_univ (0 : Fin 3))
      (Finset.prod_eq_zero (by decide : (1 : Fin 3) ∈ G.neighborFinset 0) (by simp [φ])))
  refine ⟨hpw x, by
    rw [(belief_bpStep_iterate_eq_margin (isTree_pathGraph_add_one 2) ψ φ m₀
      (by simp)).left v x, margin_def]
    exact sum_eq_zero fun y _ => hpw y⟩
end Checks
end TauCeti.GraphicalModel
