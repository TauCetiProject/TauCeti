/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Probability.GraphicalModel.Factorization
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tree factorization and belief propagation on trees

Division-free forest factorization of a globally Markov law and exactness of parallel sum-product
belief propagation on a finite tree after diameter-many steps.

## Main definitions

* `TauCeti.GraphicalModel.edgePot`, `TauCeti.GraphicalModel.pairwiseLaw`: symmetrized edge
  potential and unnormalized pairwise law on `G`.
* `TauCeti.GraphicalModel.bpStep`, `TauCeti.GraphicalModel.belief`,
  `TauCeti.GraphicalModel.edgeBelief`: unnormalized sum-product update and vertex/edge beliefs.

## Main statements

* `TauCeti.GraphicalModel.margin_mul_prod_pow_eq_prod`: division-free forest factorization of a
  normalized globally Markov law.
* `TauCeti.GraphicalModel.pairwiseLaw_factorizes`,
  `TauCeti.GraphicalModel.pairwiseLaw_isGlobalMarkov`: pairwise laws factorize and are Markov.
* `TauCeti.GraphicalModel.belief_bpStep_iterate_eq_margin`: exactness and stabilization of
  `bpStep` after `t ≥ G.diam` steps on any finite tree.

## References

* M. Mézard and A. Montanari, *Information, Physics, and Computation*, Oxford University Press,
  2009, Chapter 14, Theorems 14.1 and 14.2.
* M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Foundations and Trends in Machine Learning 1 (2008), Section 2.5.1 and Section 4.1.
-/

public section
noncomputable section

open Finset SimpleGraph
open scoped NNReal
namespace TauCeti.GraphicalModel

/-! ### Forest factorization of a globally Markov law -/

section ForestFactorization
variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V} [DecidableRel G.Adj] {p : (∀ v, X v) → ℝ≥0}

private def IsPathClosed (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ W → b ∈ W → ∀ p : G.Walk a b, p.IsPath → ∀ z ∈ p.support, z ∈ W

private def ForestEq (G : SimpleGraph V) [DecidableRel G.Adj] (p : (∀ v, X v) → ℝ≥0)
    (W : Finset V) (x : ∀ v, X v) : Prop :=
  margin p W x * ∏ w ∈ W, margin p {w} x ^ (#(G.neighborFinset w ∩ W) - 1) =
    (∏ e ∈ G.edgeFinset with e.toFinset ⊆ W, margin p e.toFinset x) *
      ∏ w ∈ W with #(G.neighborFinset w ∩ W) = 0, margin p {w} x

private theorem isPathClosed_erase {W : Finset V} (hW : IsPathClosed G W) {v : V}
    (hdeg : #(G.neighborFinset v ∩ W) ≤ 1) : IsPathClosed G (W.erase v) := by
  intro a b ha hb p hp z hz
  refine mem_erase.2 ⟨?_, hW (mem_of_mem_erase ha) (mem_of_mem_erase hb) p hp z hz⟩
  rintro rfl
  obtain ⟨p₁, p₂, _, _, happ⟩ := hp.mem_support_iff_exists_append.1 hz
  have h1 : ¬p₁.Nil := Walk.not_nil_of_ne (mem_erase.1 ha).left
  have h2 : ¬p₂.Nil := Walk.not_nil_of_ne (mem_erase.1 hb).left.symm
  have hlen1 := Walk.not_nil_iff_lt_length.1 h1; have hlen2 := Walk.not_nil_iff_lt_length.1 h2
  have hget1 : (p₁.append p₂).getVert (p₁.length - 1) = p₁.getVert (p₁.length - 1) := by
    rw [Walk.getVert_append]; simp [show p₁.length - 1 < p₁.length by omega]
  have hget2 : (p₁.append p₂).getVert (p₁.length + 1) = p₂.getVert 1 := by
    rw [Walk.getVert_append]; simp
  have hsupp : ∀ i, (p₁.append p₂).getVert i ∈ W := fun i =>
    hW (mem_of_mem_erase ha) (mem_of_mem_erase hb) p hp _ (happ ▸ Walk.getVert_mem_support _ i)
  have hw₁ : p₁.getVert (p₁.length - 1) ∈ G.neighborFinset z ∩ W := mem_inter.2
    ⟨(mem_neighborFinset G z _).2 (p₁.adj_penultimate h1).symm, hget1 ▸ hsupp _⟩
  have hw₂ : p₂.getVert 1 ∈ G.neighborFinset z ∩ W := mem_inter.2
    ⟨(mem_neighborFinset G z _).2 (p₂.adj_snd h2), hget2 ▸ hsupp _⟩
  have hinj := (happ ▸ hp).getVert_injOn (Set.mem_Iic.2 (by rw [Walk.length_append]; omega))
    (Set.mem_Iic.2 (by rw [Walk.length_append]; omega))
    (hget1.trans ((Finset.card_le_one.1 hdeg _ hw₁ _ hw₂).trans hget2.symm))
  omega

private theorem exists_card_inter_le_one (hG : G.IsAcyclic) {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, #(G.neighborFinset v ∩ W) ≤ 1 := by
  classical
  have : Nonempty (W : Set V) := hW.to_subtype
  obtain ⟨⟨v, hv⟩, hdeg⟩ := (hG.induce (W : Set V)).exists_degree_le_one
  rw [← card_neighborFinset_eq_degree] at hdeg
  have hcard : #((G.induce (W : Set V)).neighborFinset ⟨v, hv⟩) = #(G.neighborFinset v ∩ W) :=
    Finset.card_bij (fun w _ => w.val) (fun w hw => mem_inter.2 ⟨(mem_neighborFinset G v _).2
      ((mem_neighborFinset _ ⟨v, hv⟩ w).1 hw), w.property⟩) (fun _ _ _ _ h => Subtype.ext h)
      fun w hw => ⟨⟨w, (mem_inter.1 hw).right⟩, (mem_neighborFinset _ _ _).2
        ((mem_neighborFinset G v w).1 (mem_inter.1 hw).left), rfl⟩
  exact ⟨v, hv, hcard ▸ hdeg⟩

private theorem isSep_erase {W : Finset V} (S : Finset V) (hW : IsPathClosed G W) {v : V}
    (hv : v ∈ W) (hS : G.neighborFinset v ∩ W ⊆ S) :
    G.IsVertexSetSeparator (S : Set V) (({v} : Finset V) : Set V)
      ((W.erase v : Finset V) : Set V) :=
  isVertexSetSeparator_def.2 fun a ha b hb q => by
    obtain rfl : a = v := by simpa using ha
    obtain ⟨hbne, hbW⟩ := mem_erase.1 (mem_coe.1 hb)
    exact ⟨q.bypass.snd, q.support_bypass_subset_support (q.bypass.getVert_mem_support 1),
      mem_coe.2 <| hS <| mem_inter.2 ⟨(mem_neighborFinset G a _).2
        (q.bypass.adj_snd (Walk.not_nil_of_ne hbne.symm)),
        hW hv hbW q.bypass q.bypass_isPath _ (q.bypass.getVert_mem_support 1)⟩⟩

private theorem neighborInter_erase_of_not_adj {W : Finset V} {v w : V} (h : ¬G.Adj v w) :
    G.neighborFinset w ∩ W = G.neighborFinset w ∩ W.erase v := by
  ext z; simp only [mem_inter, mem_neighborFinset, mem_erase]
  exact ⟨fun ⟨hwz, hzW⟩ => ⟨hwz, fun hv => h (hv ▸ hwz.symm), hzW⟩, fun ⟨hwz, _, hzW⟩ => ⟨hwz, hzW⟩⟩

private theorem forest_factor_isolated (hp : ∑ y, p y = 1) (hM : G.IsGlobalMarkov p)
    {W : Finset V} (hW : IsPathClosed G W) {v : V} (hv : v ∈ W)
    (hnb : G.neighborFinset v ∩ W = ∅) (x : ∀ v, X v) (ih : ForestEq G p (W.erase v) x) :
    ForestEq G p W x := by
  have hnot : ∀ w ∈ W, ¬G.Adj v w := fun w hw hadj =>
    notMem_empty w (hnb ▸ mem_inter.2 ⟨(mem_neighborFinset G v w).2 hadj, hw⟩)
  have hci := condIndep_iff.1 ((isGlobalMarkov_def.1 hM) (isSep_erase ∅ hW hv (by simp [hnb]))) x
  simp only [margin_empty, hp, one_mul, union_empty, singleton_union, insert_erase hv] at hci
  have hrest : ∀ w ∈ W.erase v, G.neighborFinset w ∩ W = G.neighborFinset w ∩ W.erase v :=
    fun w hw => neighborInter_erase_of_not_adj (hnot w (mem_of_mem_erase hw))
  have hedges : (G.edgeFinset.filter fun e => e.toFinset ⊆ W) =
      G.edgeFinset.filter fun e => e.toFinset ⊆ W.erase v := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.toFinset_mk_eq,
        insert_subset_iff, singleton_subset_iff, mem_erase]
      exact ⟨fun ⟨hab, ha, hb⟩ => ⟨hab, ⟨fun h => hnot b hb (h ▸ hab), ha⟩,
          ⟨fun h => hnot a ha (h ▸ hab.symm), hb⟩⟩, fun ⟨hab, ⟨_, ha⟩, ⟨_, hb⟩⟩ => ⟨hab, ha, hb⟩⟩
  have hiso : (W.filter fun w => #(G.neighborFinset w ∩ W) = 0) =
      insert v ((W.erase v).filter fun w => #(G.neighborFinset w ∩ W.erase v) = 0) := by
    ext w; simp only [mem_filter, mem_insert, mem_erase]
    exact ⟨fun ⟨hw, h0⟩ => if hwv : w = v then Or.inl hwv else
        Or.inr ⟨⟨hwv, hw⟩, hrest w (mem_erase.2 ⟨hwv, hw⟩) ▸ h0⟩, by
      rintro (rfl | ⟨⟨hwv, hw⟩, h0⟩)
      exacts [⟨hv, by simp [hnb]⟩, ⟨hw, (hrest w (mem_erase.2 ⟨hwv, hw⟩)).symm ▸ h0⟩]⟩
  rw [ForestEq, hci, ← mul_prod_erase W _ hv, hnb, card_empty, pow_zero, one_mul,
    prod_congr rfl fun w hw => by rw [hrest w hw], hedges, hiso, prod_insert (by simp),
    mul_assoc, ih]; ring

private theorem filter_edgeFinset_leaf {W : Finset V} {v u : V} (hv : v ∈ W)
    (hnb : G.neighborFinset v ∩ W = {u}) :
    (G.edgeFinset.filter fun e => e.toFinset ⊆ W) =
      insert s(v, u) (G.edgeFinset.filter fun e => e.toFinset ⊆ W.erase v) ∧
      s(v, u) ∉ G.edgeFinset.filter (fun e => e.toFinset ⊆ W.erase v) := by
  have ⟨hvu, huW⟩ : G.Adj v u ∧ u ∈ W := by simpa using (by simp [hnb] : u ∈ G.neighborFinset v ∩ W)
  refine ⟨?_, fun h => (mem_erase.1 ((mem_filter.1 h).right
    (by simp [Sym2.toFinset_mk_eq]))).left rfl⟩
  ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_filter, mem_edgeFinset, mem_edgeSet, mem_insert, Sym2.toFinset_mk_eq,
      insert_subset_iff, singleton_subset_iff, mem_erase, Sym2.eq_iff]
    refine ⟨?_, by rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hab, ⟨_, ha⟩, ⟨_, hb⟩⟩)
                   exacts [⟨hvu, hv, huW⟩, ⟨hvu.symm, huW, hv⟩, ⟨hab, ha, hb⟩]⟩
    rintro ⟨hab, haW, hbW⟩
    exact if hav : a = v then Or.inl (Or.inl ⟨hav, mem_singleton.1 <| hnb ▸ mem_inter.2
        ⟨(mem_neighborFinset G v b).2 (hav ▸ hab), hbW⟩⟩)
      else if hbv : b = v then Or.inl (Or.inr ⟨mem_singleton.1 <| hnb ▸ mem_inter.2
        ⟨(mem_neighborFinset G v a).2 (hbv ▸ hab.symm), haW⟩, hbv⟩)
      else Or.inr ⟨hab, ⟨hav, haW⟩, ⟨hbv, hbW⟩⟩

private theorem leaf_degree_iso_split {W : Finset V} {v u : V} (hv : v ∈ W)
    (hnb : G.neighborFinset v ∩ W = {u}) :
    #(G.neighborFinset u ∩ W) = #(G.neighborFinset u ∩ W.erase v) + 1 ∧
      (∀ w ∈ (W.erase v).erase u, G.neighborFinset w ∩ W = G.neighborFinset w ∩ W.erase v) ∧
      ((W.erase v).filter fun w => #(G.neighborFinset w ∩ W.erase v) = 0).erase u =
        W.filter fun w => #(G.neighborFinset w ∩ W) = 0 := by
  have ⟨hvu, _⟩ : G.Adj v u ∧ u ∈ W := by simpa using (by simp [hnb] : u ∈ G.neighborFinset v ∩ W)
  have hu_card : #(G.neighborFinset u ∩ W) = #(G.neighborFinset u ∩ W.erase v) + 1 := by
    rw [← card_insert_of_notMem (show v ∉ G.neighborFinset u ∩ W.erase v by simp),
      ← inter_insert_of_mem ((mem_neighborFinset G u v).2 hvu.symm), insert_erase hv]
  have hrest : ∀ w ∈ (W.erase v).erase u,
      G.neighborFinset w ∩ W = G.neighborFinset w ∩ W.erase v := fun w hw =>
    neighborInter_erase_of_not_adj fun hadj => (mem_erase.1 hw).left <| mem_singleton.1 <| hnb ▸
      mem_inter.2 ⟨(mem_neighborFinset G v w).2 hadj, mem_of_mem_erase (mem_of_mem_erase hw)⟩
  refine ⟨hu_card, hrest, ?_⟩
  ext w; simp only [mem_erase, mem_filter]
  by_cases hwu : w = u; · subst hwu; simp [hu_card]
  by_cases hwv : w = v; · subst hwv; simp [hnb]
  have hr := fun hw => hrest w (mem_erase.2 ⟨hwu, mem_erase.2 ⟨hwv, hw⟩⟩)
  exact ⟨fun ⟨_, ⟨_, hw⟩, h0⟩ => ⟨hw, (hr hw).symm ▸ h0⟩,
    fun ⟨hw, h0⟩ => ⟨hwu, ⟨hwv, hw⟩, hr hw ▸ h0⟩⟩

private theorem forest_factor_leaf (hM : G.IsGlobalMarkov p) {W : Finset V} (hW : IsPathClosed G W)
    {v u : V} (hv : v ∈ W) (hnb : G.neighborFinset v ∩ W = {u}) (x : ∀ v, X v)
    (ih : ForestEq G p (W.erase v) x) : ForestEq G p W x := by
  have ⟨hvu, huW⟩ : G.Adj v u ∧ u ∈ W := by simpa using (by simp [hnb] : u ∈ G.neighborFinset v ∩ W)
  have hu_mem : u ∈ W.erase v := mem_erase.2 ⟨hvu.ne', huW⟩
  obtain ⟨hedges, hnotmem⟩ := filter_edgeFinset_leaf hv hnb
  rw [ForestEq, hedges, prod_insert hnotmem]
  rcases eq_or_ne (margin p {u} x) 0 with hu0 | hu0
  · rw [margin_eq_zero_of_subset (singleton_subset_iff.2 huW) hu0, zero_mul,
      margin_eq_zero_of_subset (by simp [Sym2.toFinset_mk_eq]) hu0, zero_mul, zero_mul]
  · obtain ⟨hu_card, hrest, hiso⟩ := leaf_degree_iso_split hv hnb
    have hci := condIndep_iff.1 ((isGlobalMarkov_def.1 hM)
      (isSep_erase {u} hW hv (by simp [hnb]))) x
    rw [singleton_union, insert_erase hv, union_eq_left.2 (singleton_subset_iff.2 huW),
      show ({v} ∪ {u} : Finset V) = s(v, u).toFinset by simp [Sym2.toFinset_mk_eq],
      union_eq_left.2 (singleton_subset_iff.2 hu_mem)] at hci
    let R := ∏ w ∈ (W.erase v).erase u, margin p {w} x ^ (#(G.neighborFinset w ∩ W.erase v) - 1)
    have hpow_eq : (∏ w ∈ W, margin p {w} x ^ (#(G.neighborFinset w ∩ W) - 1)) =
        margin p {u} x ^ #(G.neighborFinset u ∩ W.erase v) * R := by
      rw [← mul_prod_erase W _ hv, hnb, card_singleton, Nat.sub_self, pow_zero, one_mul,
        ← mul_prod_erase (W.erase v) _ hu_mem, hu_card, Nat.add_sub_cancel,
        prod_congr rfl fun w hw => by rw [hrest w hw]]
    rw [ForestEq, ← mul_prod_erase (W.erase v) _ hu_mem] at ih
    refine mul_left_cancel₀ hu0 ?_; rw [← mul_assoc, hci, hpow_eq]
    rcases Nat.eq_zero_or_pos #(G.neighborFinset u ∩ W.erase v) with h0 | hpos
    · rw [← mul_prod_erase _ _ (mem_filter.2 ⟨hu_mem, h0⟩), hiso, h0] at ih
      rw [h0]; simp only [Nat.zero_sub, pow_zero, one_mul] at ih ⊢; rw [mul_assoc, ih]; ring
    · rw [erase_eq_of_notMem (by simp [Finset.card_pos.1 hpos])] at hiso
      rw [hiso] at ih; rw [← Nat.sub_add_cancel hpos, pow_succ']
      calc _ = margin p {u} x * (margin p s(v, u).toFinset x * (margin p (W.erase v) x *
                (margin p {u} x ^ (#(G.neighborFinset u ∩ W.erase v) - 1) * R))) := by ring
        _ = _ := by rw [ih]; ring

private theorem forest_factor_pathClosed (hG : G.IsAcyclic) (hp : ∑ y, p y = 1)
    (hM : G.IsGlobalMarkov p) (x : ∀ v, X v) :
    ∀ (n : ℕ) (W : Finset V), #W = n → IsPathClosed G W → ForestEq G p W x := by
  intro n; induction n with
  | zero => intro W hW _; rw [ForestEq, Finset.card_eq_zero.1 hW]; simp [hp]
  | succ k ih =>
    intro W hW hclosed
    obtain ⟨v, hv, hdeg⟩ := exists_card_inter_le_one hG (Finset.card_pos.1 (show 0 < #W by omega))
    have ih' := ih (W.erase v) (by rw [card_erase_of_mem hv, hW]; omega)
      (isPathClosed_erase hclosed hdeg)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg with h0 | h1
    · exact forest_factor_isolated hp hM hclosed hv (Finset.card_eq_zero.1 h0) x ih'
    · obtain ⟨u, hnb⟩ := Finset.card_eq_one.1 h1; exact forest_factor_leaf hM hclosed hv hnb x ih'

/-- **Forest factorization of a globally Markov law (division-free form).** On a finite forest `G`,
every normalized globally Markov law `p` satisfies
`p x * ∏ v, margin p {v} x ^ (G.degree v - 1) =`
`(∏ e ∈ G.edgeFinset, margin p e.toFinset x) * ∏ v with G.degree v = 0, margin p {v} x`. -/
theorem margin_mul_prod_pow_eq_prod (hG : G.IsAcyclic) (hp : ∑ x, p x = 1)
    (hM : G.IsGlobalMarkov p) (x : ∀ v, X v) :
    p x * ∏ v, margin p {v} x ^ (G.degree v - 1) =
      (∏ e ∈ G.edgeFinset, margin p e.toFinset x) *
        ∏ v ∈ univ.filter (fun v => G.degree v = 0), margin p {v} x := by
  simpa [ForestEq, margin_univ, card_neighborFinset_eq_degree] using
    forest_factor_pathClosed hG hp hM x #univ univ rfl fun _ _ _ _ _ _ _ _ => mem_univ _
end ForestFactorization

/-! ### Pairwise models and belief propagation -/

section PairwiseDefs
variable {V : Type*} {X : V → Type*}

/-- The symmetrized edge potential `φ u v a b * φ v u b a`. -/
def edgePot (φ : (u v : V) → X u → X v → ℝ≥0) (u v : V) (a : X u) (b : X v) : ℝ≥0 :=
  φ u v a b * φ v u b a

/-- The edge potential is symmetric under exchanging `(u, a)` and `(v, b)`. -/
theorem edgePot_symm (φ : (u v : V) → X u → X v → ℝ≥0) (u v : V) (a : X u) (b : X v) :
    edgePot φ v u b a = edgePot φ u v a b := mul_comm _ _

variable [Fintype V]

/-- The unnormalized pairwise law on `G`:
`∏ v, ψ v (x v) * ∏ u, ∏ v ∈ G.neighborFinset u, φ u v (x u) (x v)`. -/
def pairwiseLaw (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (x : ∀ v, X v) : ℝ≥0 :=
  (∏ v, ψ v (x v)) * ∏ u, ∏ v ∈ G.neighborFinset u, φ u v (x u) (x v)

private theorem factorizes_mul {G : SimpleGraph V} {p q : (∀ v, X v) → ℝ≥0}
    (hp : G.Factorizes p) (hq : G.Factorizes q) : G.Factorizes (fun x => p x * q x) := by
  classical
  obtain ⟨f, hf, hf1, hp⟩ := factorizes_iff_exists_prod_univ.1 hp
  obtain ⟨g, hg, hg1, hq⟩ := factorizes_iff_exists_prod_univ.1 hq
  exact factorizes_iff_exists_prod_univ.2 ⟨fun C x => f C x * g C x,
    fun C _ _ h => by dsimp only; rw [hf C h, hg C h], fun C hC => funext fun x => by
      simp [hf1 C hC, hg1 C hC], fun x => by rw [hp, hq, prod_mul_distrib]⟩

private theorem factorizes_of_clique {G : SimpleGraph V} {C₀ : Finset V}
    (hC₀ : G.IsClique (C₀ : Set V)) {f : (∀ v, X v) → ℝ≥0} (hf : DependsOn f (C₀ : Set V)) :
    G.Factorizes f := by
  classical
  exact factorizes_iff_exists_prod_univ.2 ⟨fun C => if C = C₀ then f else 1,
    fun C => by dsimp only; split_ifs with h; exacts [h ▸ hf, (dependsOn_const 1).mono (by simp)],
    fun C hC => by simp [show C ≠ C₀ from fun h => hC (h ▸ hC₀)],
    fun x => by simp [apply_ite (fun g : (∀ v, X v) → ℝ≥0 => g x)]⟩

private theorem factorizes_prod {ι : Type*} {G : SimpleGraph V} (s : Finset ι)
    (f : ι → (∀ v, X v) → ℝ≥0) (hf : ∀ i ∈ s, G.Factorizes (f i)) :
    G.Factorizes (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using factorizes_of_clique (G := G) (C₀ := ∅) (by simp)
      (by simpa using dependsOn_const (1 : ℝ≥0))
  | insert i t hit ih =>
    simp_rw [prod_insert hit]
    exact factorizes_mul (hf i (mem_insert_self i t)) (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- Every pairwise law factorizes over the complete sets of `G`. -/
theorem pairwiseLaw_factorizes (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) :
    G.Factorizes (pairwiseLaw G ψ φ) := by
  classical
  refine factorizes_mul (factorizes_prod univ (fun v x => ψ v (x v)) fun v _ =>
    factorizes_of_clique (C₀ := {v}) (by simp) fun _ _ h => by rw [h v (by simp)])
    (factorizes_prod univ (fun u x => ∏ v ∈ G.neighborFinset u, φ u v (x u) (x v)) fun u _ =>
      factorizes_prod (G.neighborFinset u) (fun v x => φ u v (x u) (x v)) fun v hv =>
        factorizes_of_clique (C₀ := {u, v}) (fun a ha b hb hab => ?_)
          fun _ _ h => by rw [h u (by simp), h v (by simp)])
  have huv := (mem_neighborFinset G u v).1 hv
  simp only [mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, huv, huv.symm, absurd rfl hab]

/-- Every pairwise law is globally Markov for `G`. -/
theorem pairwiseLaw_isGlobalMarkov [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) : G.IsGlobalMarkov (pairwiseLaw G ψ φ) :=
  (pairwiseLaw_factorizes G ψ φ).isGlobalMarkov

/-- One parallel step of the sum-product (belief propagation) update with unnormalized messages. -/
def bpStep [DecidableEq V] [∀ v, Fintype (X v)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0) :
    (u v : V) → X v → ℝ≥0 :=
  fun u v b => ∑ a, ψ u a * edgePot φ u v a b * ∏ w ∈ (G.neighborFinset u).erase v, m w u a

/-- The vertex belief at `v`: `ψ v a * ∏ u ∈ G.neighborFinset v, m u v a`. -/
def belief (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (m : (u v : V) → X v → ℝ≥0) (v : V) (a : X v) : ℝ≥0 :=
  ψ v a * ∏ u ∈ G.neighborFinset v, m u v a

/-- The pairwise belief on the edge `uv`. -/
def edgeBelief [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0) (u v : V) (a : X u)
    (b : X v) : ℝ≥0 :=
  ψ u a * ψ v b * edgePot φ u v a b * (∏ w ∈ (G.neighborFinset u).erase v, m w u a) *
    ∏ w ∈ (G.neighborFinset v).erase u, m w v b

/-- The edge belief is symmetric under exchanging `(u, a)` and `(v, b)`. -/
theorem edgeBelief_symm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0) (m : (u v : V) → X v → ℝ≥0)
    (u v : V) (a : X u) (b : X v) :
    edgeBelief G ψ φ m v u b a = edgeBelief G ψ φ m u v a b := by
  simp only [edgeBelief, edgePot_symm]; ring
end PairwiseDefs

/-! ### Directed tree branches and heights -/

section TreeBranches
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def treeBranch (G : SimpleGraph V) (u v : V) : Finset V :=
  univ.filter fun z => G.dist u z < G.dist v z

private def branchHeight (G : SimpleGraph V) (u v : V) : ℕ :=
  1 + (treeBranch G u v).sup (G.dist u)

private theorem mem_treeBranch_iff_dist_eq (hT : G.IsTree) {u v z : V} (huv : G.Adj u v) :
    z ∈ treeBranch G u v ↔ G.dist v z = G.dist u z + 1 := by
  have h := hT.dist_eq_dist_add_one_of_adj z huv
  rw [dist_comm (u := z) (v := u), dist_comm (u := z) (v := v)] at h
  simp only [treeBranch, mem_filter, mem_univ, true_and]; omega

private theorem notMem_treeBranch_iff (hT : G.IsTree) {u v z : V} (huv : G.Adj u v) :
    z ∉ treeBranch G u v ↔ z ∈ treeBranch G v u := by
  have h := hT.dist_eq_dist_add_one_of_adj z huv
  rw [dist_comm (u := z) (v := u), dist_comm (u := z) (v := v)] at h
  rw [mem_treeBranch_iff_dist_eq hT huv, mem_treeBranch_iff_dist_eq hT huv.symm]; omega

private theorem mem_treeBranch_self (hT : G.IsTree) {u v : V} (huv : G.Adj u v) :
    u ∈ treeBranch G u v := by
  rw [mem_treeBranch_iff_dist_eq hT huv, dist_self, dist_eq_one_iff_adj.2 huv.symm]

private theorem notMem_treeBranch_target (hT : G.IsTree) {u v : V} (huv : G.Adj u v) :
    v ∉ treeBranch G u v := (notMem_treeBranch_iff hT huv).2 (mem_treeBranch_self hT huv.symm)

private theorem eq_of_mem_treeBranch_of_notMem_of_adj (hT : G.IsTree) {u v a b : V}
    (huv : G.Adj u v) (ha : a ∈ treeBranch G u v) (hb : b ∉ treeBranch G u v)
    (hab : G.Adj a b) : a = u ∧ b = v := by
  have hda := (mem_treeBranch_iff_dist_eq hT huv).1 ha
  have hdb := (mem_treeBranch_iff_dist_eq hT huv.symm).1 ((notMem_treeBranch_iff hT huv).1 hb)
  have h1 : G.dist u b ≤ G.dist u a + 1 :=
    (hT.connected.dist_triangle (v := a)).trans (by rw [dist_eq_one_iff_adj.2 hab])
  have h2 : G.dist v a ≤ G.dist v b + 1 :=
    (hT.connected.dist_triangle (v := b)).trans (by rw [dist_eq_one_iff_adj.2 hab.symm])
  obtain ⟨p, _, hplen⟩ := hT.connected.exists_path_of_dist u a
  obtain ⟨q, _, hqlen⟩ := hT.connected.exists_path_of_dist v b
  have hpath : p.concat hab = Walk.cons huv q := congrArg Subtype.val <|
    (hT.isAcyclic.subsingleton_path u b).elim
      ⟨_, (p.concat hab).isPath_of_length_eq_dist (by rw [Walk.length_concat]; omega)⟩
      ⟨_, (Walk.cons huv q).isPath_of_length_eq_dist (by rw [Walk.length_cons]; omega)⟩
  cases p with
  | nil =>
    exact ⟨rfl, (hT.connected.dist_eq_zero_iff.1 (by simp only [dist_self] at *; omega)).symm⟩
  | @cons _ w _ _ p' =>
    exfalso; have hw : w = v := by simpa [Walk.concat_cons] using congrArg Walk.snd hpath
    have hle : G.dist v a ≤ p'.length := hw ▸ G.dist_le p'
    simp only [Walk.length_cons] at hplen; omega

private theorem branchHeight_le_diam (hT : G.IsTree) {u v : V} (huv : G.Adj u v) :
    branchHeight G u v ≤ G.diam := by
  have := hT.connected.nonempty
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup _ ⟨u, mem_treeBranch_self hT huv⟩ (G.dist u)
  rw [branchHeight, add_comm, hmax, ← (mem_treeBranch_iff_dist_eq hT huv).1 hz]
  exact G.dist_le_diam (connected_iff_ediam_ne_top.1 hT.connected)

variable [DecidableEq V] [DecidableRel G.Adj]

private theorem treeBranch_neighborFinset_partition (hT : G.IsTree) (v : V) :
    (G.neighborFinset v : Set V).PairwiseDisjoint (fun u => treeBranch G u v) ∧
      (G.neighborFinset v).biUnion (fun u => treeBranch G u v) = univ.erase v := by
  refine ⟨fun u₁ hu₁ u₂ hu₂ hne => Finset.disjoint_left.2 fun z hz₁ hz₂ => hne ?_, ?_⟩
  · obtain ⟨_, _, huniq⟩ := hT.isAcyclic.existsUnique_adj_dist_lt (hT.connected z v) fun h =>
      notMem_treeBranch_target hT ((mem_neighborFinset G v u₁).1 hu₁).symm (h ▸ hz₁)
    exact (huniq u₁ ⟨(mem_neighborFinset G v u₁).1 hu₁, by
      simpa [treeBranch, dist_comm] using (mem_filter.1 hz₁).right⟩).trans (huniq u₂
      ⟨(mem_neighborFinset G v u₂).1 hu₂, by simpa [treeBranch, dist_comm] using
        (mem_filter.1 hz₂).right⟩).symm
  · ext z; simp only [mem_biUnion, mem_neighborFinset, mem_erase, mem_univ, and_true]
    refine ⟨by rintro ⟨u, hvu, hzu⟩ rfl; exact notMem_treeBranch_target hT hvu.symm hzu,
      fun h => ?_⟩
    obtain ⟨u, ⟨hvu, hlt⟩, _⟩ := hT.isAcyclic.existsUnique_adj_dist_lt (hT.connected z v) h.symm
    exact ⟨u, hvu, mem_filter.2 ⟨mem_univ z, by simpa [dist_comm] using hlt⟩⟩

private theorem treeBranch_erase_partition (hT : G.IsTree) {u v : V} (huv : G.Adj u v) :
    ((G.neighborFinset u).erase v).biUnion (fun w => treeBranch G w u) =
      (treeBranch G u v).erase u := by
  obtain ⟨hdisj, hcov⟩ := treeBranch_neighborFinset_partition hT u
  ext z; simp only [mem_biUnion, mem_erase]
  refine ⟨fun ⟨w, ⟨hwv, hwu⟩, hzw⟩ => ⟨fun h => notMem_treeBranch_target hT
      ((mem_neighborFinset G u w).1 hwu).symm (h ▸ hzw), (notMem_treeBranch_iff hT huv.symm).1
      (Finset.disjoint_left.1 (hdisj (mem_coe.2 hwu) (mem_coe.2 ((mem_neighborFinset G u v).2 huv))
        hwv) hzw)⟩, fun ⟨hzu, hzt⟩ => ?_⟩
  obtain ⟨w, hwu, hzw⟩ := mem_biUnion.1 (hcov.symm ▸ mem_erase.2 ⟨hzu, mem_univ z⟩)
  exact ⟨w, ⟨fun h => (notMem_treeBranch_iff hT huv).2 (h ▸ hzw) hzt, hwu⟩, hzw⟩

private theorem branchHeight_lt_of_mem_erase (hT : G.IsTree) {u v w : V} (huv : G.Adj u v)
    (hw : w ∈ (G.neighborFinset u).erase v) : branchHeight G w u + 1 ≤ branchHeight G u v := by
  have hwu : G.Adj w u := ((mem_neighborFinset G u w).1 (mem_of_mem_erase hw)).symm
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup (treeBranch G w u)
    ⟨w, mem_treeBranch_self hT hwu⟩ (G.dist w)
  have hdist := ((mem_treeBranch_iff_dist_eq hT hwu).1 hz).symm
  have hle : G.dist u z ≤ (treeBranch G u v).sup (G.dist u) := Finset.le_sup (f := G.dist u)
    (mem_of_mem_erase (treeBranch_erase_partition hT huv ▸ mem_biUnion.2 ⟨w, hw, hz⟩))
  rw [branchHeight, branchHeight, hmax]; omega
end TreeBranches

/-! ### Exactness of sum-product belief propagation on trees -/

section TreeBPExact
variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  {G : SimpleGraph V} [DecidableRel G.Adj]

private def subWeight (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (S : Finset V) (x : ∀ v, X v) : ℝ≥0 :=
  (∏ v ∈ S, ψ v (x v)) * ∏ a ∈ S, ∏ b ∈ G.neighborFinset a ∩ S, φ a b (x a) (x b)

private theorem branch_edge_prod (hT : G.IsTree) (φ : (u v : V) → X u → X v → ℝ≥0) {u v : V}
    (huv : G.Adj u v) {S : Finset V} (hsub : insert v (treeBranch G u v) ⊆ S) (x : ∀ v, X v) :
    (∏ a ∈ treeBranch G u v, ∏ b ∈ G.neighborFinset a ∩ S, φ a b (x a) (x b)) =
      φ u v (x u) (x v) *
        ∏ a ∈ treeBranch G u v, ∏ b ∈ G.neighborFinset a ∩ treeBranch G u v, φ a b (x a) (x b) := by
  have huT := mem_treeBranch_self hT huv
  have hTsub : treeBranch G u v ⊆ S := (subset_insert v _).trans hsub
  have hnb_u : G.neighborFinset u ∩ S = insert v (G.neighborFinset u ∩ treeBranch G u v) := by
    ext z; simp only [mem_inter, mem_neighborFinset, mem_insert]
    exact ⟨fun ⟨huz, _⟩ => if h : z ∈ treeBranch G u v then Or.inr ⟨huz, h⟩ else
        Or.inl (eq_of_mem_treeBranch_of_notMem_of_adj hT huv huT h huz).right,
      by rintro (rfl | ⟨huz, hzT⟩); exacts [⟨huv, hsub (mem_insert_self _ _)⟩, ⟨huz, hTsub hzT⟩]⟩
  rw [← mul_prod_erase (treeBranch G u v) _ huT, ← mul_prod_erase (treeBranch G u v) _ huT, hnb_u,
    prod_insert (by simp [notMem_treeBranch_target hT huv]), mul_assoc]
  congr 2; refine prod_congr rfl fun a ha => prod_congr ?_ fun _ _ => rfl
  obtain ⟨hau, haT⟩ := mem_erase.1 ha; ext z; simp only [mem_inter, mem_neighborFinset]
  exact ⟨fun ⟨haz, _⟩ => ⟨haz, by_contra fun hz =>
      hau (eq_of_mem_treeBranch_of_notMem_of_adj hT huv haT hz haz).left⟩,
    fun ⟨haz, hzT⟩ => ⟨haz, hTsub hzT⟩⟩

section SubWeight
variable (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0)

private theorem dependsOn_subWeight (S : Finset V) :
    DependsOn (subWeight G ψ φ S) (S : Set V) := fun _ _ hxy =>
  congrArg₂ (· * ·) (prod_congr rfl fun v hv => by rw [hxy v (mem_coe.2 hv)])
    (prod_congr rfl fun a ha => prod_congr rfl fun b hb => by
      rw [hxy a (mem_coe.2 ha), hxy b (mem_coe.2 (mem_inter.1 hb).right)])

private theorem subWeight_star_split (hT : G.IsTree) (r : V) {N : Finset V}
    (hN : N ⊆ G.neighborFinset r) (x : ∀ v, X v) :
    subWeight G ψ φ (insert r (N.biUnion fun w => treeBranch G w r)) x =
      ψ r (x r) * ∏ w ∈ N, (edgePot φ w r (x w) (x r) * subWeight G ψ φ (treeBranch G w r) x) := by
  have hdisjN := (treeBranch_neighborFinset_partition hT r).left.subset fun w hw => hN hw
  have hrM : r ∉ N.biUnion (fun w => treeBranch G w r) := by
    simpa using fun w hw => notMem_treeBranch_target hT ((mem_neighborFinset G r w).1 (hN hw)).symm
  have hnb_r : G.neighborFinset r ∩ insert r (N.biUnion fun w => treeBranch G w r) = N := by
    ext z; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_biUnion]
    exact ⟨by rintro ⟨hrz, rfl | ⟨w, hw, hzw⟩⟩; · exact absurd rfl hrz.ne
              have hwr := ((mem_neighborFinset G r w).1 (hN hw)).symm
              exact (eq_of_mem_treeBranch_of_notMem_of_adj hT hwr hzw
                (notMem_treeBranch_target hT hwr) hrz.symm).left ▸ hw,
      fun hz => ⟨(mem_neighborFinset G r z).1 (hN hz),
        Or.inr ⟨z, hz, mem_treeBranch_self hT ((mem_neighborFinset G r z).1 (hN hz)).symm⟩⟩⟩
  rw [subWeight, prod_insert hrM, prod_insert hrM, prod_biUnion hdisjN, prod_biUnion hdisjN, hnb_r,
    prod_congr rfl fun w hw => branch_edge_prod hT φ ((mem_neighborFinset G r w).1 (hN hw)).symm
      (insert_subset (mem_insert_self r _) fun z hz =>
        mem_insert_of_mem (mem_biUnion.2 ⟨w, hw, hz⟩)) x]
  simp_rw [subWeight, edgePot, prod_mul_distrib]; ring

private theorem pairwiseLaw_edge_split (hT : G.IsTree) {u v : V} (huv : G.Adj u v)
    (x : ∀ v, X v) :
    pairwiseLaw G ψ φ x = edgePot φ u v (x u) (x v) * subWeight G ψ φ (treeBranch G u v) x *
      subWeight G ψ φ (treeBranch G v u) x := by
  have hdisj := Finset.disjoint_left.2 fun z h₁ h₂ => (notMem_treeBranch_iff hT huv).2 h₂ h₁
  have hunion : treeBranch G u v ∪ treeBranch G v u = univ := by
    ext z; simp only [mem_union, mem_univ, iff_true]
    exact if h : z ∈ treeBranch G u v then Or.inl h else Or.inr ((notMem_treeBranch_iff hT huv).1 h)
  have h1 := branch_edge_prod hT φ huv (subset_univ _) x
  have h2 := branch_edge_prod hT φ huv.symm (subset_univ _) x
  simp only [inter_univ] at h1 h2
  rw [pairwiseLaw, ← hunion, prod_union hdisj, prod_union hdisj, h1, h2, subWeight, subWeight,
    edgePot]; ring

private theorem bpStep_iterate_option [∀ v, Fintype (X v)] (m : (u v : V) → X v → ℝ≥0) (t : ℕ) :
    (bpStep G (fun v => Option.elim' 0 (ψ v))
      (fun u v => Option.elim' (fun _ => 0) fun a => Option.elim' 0 (φ u v a)))^[t]
      (fun u v => Option.elim' 0 (m u v)) =
      fun u v => Option.elim' 0 ((bpStep G ψ φ)^[t] m u v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; funext u v b
    cases b with
    | none => simp [bpStep, edgePot]
    | some b =>
      simp only [bpStep, Fintype.sum_option, Option.elim'_none, Option.elim'_some,
        zero_mul, zero_add]; rfl
end SubWeight

section AgreeOutside
variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private def agreeOutside (S : Finset V) (x₀ : ∀ v, X v) : Finset (∀ v, X v) :=
  univ.filter fun y => ∀ v ∉ S, y v = x₀ v

private theorem mem_agreeOutside {S : Finset V} {x₀ y : ∀ v, X v} :
    y ∈ agreeOutside S x₀ ↔ ∀ v ∉ S, y v = x₀ v := by simp [agreeOutside]

private theorem sum_agreeOutside_congr {S : Finset V} {f : (∀ v, X v) → ℝ≥0}
    (hf : DependsOn f (S : Set V)) (x₁ x₂ : ∀ v, X v) :
    ∑ y ∈ agreeOutside S x₁, f y = ∑ y ∈ agreeOutside S x₂, f y :=
  Finset.sum_bij (fun y _ v => if v ∈ S then y v else x₂ v)
    (fun _ _ => mem_agreeOutside.2 fun _ hv => by simp [hv])
    (fun _ hy₁ _ hy₂ h => funext fun v => if hv : v ∈ S then (by simpa [hv] using congrFun h v)
      else (mem_agreeOutside.1 hy₁ v hv).trans (mem_agreeOutside.1 hy₂ v hv).symm)
    (fun z hz => ⟨fun v => if v ∈ S then z v else x₁ v, mem_agreeOutside.2 fun _ hv => by simp [hv],
      funext fun v => by by_cases hv : v ∈ S <;> simp [hv, mem_agreeOutside.1 hz]⟩)
    fun _ _ => hf fun _ hv => by simp [mem_coe.1 hv]

private theorem sum_agreeOutside_union_mul {A B C D : Finset V} (hAB : Disjoint A B)
    (hCB : Disjoint C B) (hAD : Disjoint A D) {f g : (∀ v, X v) → ℝ≥0}
    (hf : DependsOn f (C : Set V)) (hg : DependsOn g (D : Set V)) (x₀ : ∀ v, X v) :
    ∑ y ∈ agreeOutside (A ∪ B) x₀, f y * g y =
      (∑ y ∈ agreeOutside A x₀, f y) * ∑ y ∈ agreeOutside B x₀, g y := by
  rw [sum_mul_sum, ← sum_product']
  refine (Finset.sum_bij (fun p _ v => if v ∈ A then p.fst v else p.snd v) ?_ ?_ ?_ ?_).symm
  · rintro ⟨_, _⟩ hp; rw [mem_product, mem_agreeOutside, mem_agreeOutside] at hp
    exact mem_agreeOutside.2 fun v hv => by
      simpa [show v ∉ A from fun h => hv (mem_union_left B h)] using
        hp.right v (fun h => hv (mem_union_right A h))
  · rintro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq; rw [mem_product, mem_agreeOutside, mem_agreeOutside] at h₁ h₂
    exact Prod.ext (funext fun v => if hv : v ∈ A then (by simpa [hv] using congrFun heq v)
        else (h₁.left v hv).trans (h₂.left v hv).symm)
      (funext fun v => if hv : v ∈ B then
        (by simpa [Finset.disjoint_right.1 hAB hv] using congrFun heq v)
        else (h₁.right v hv).trans (h₂.right v hv).symm)
  · intro z hz
    refine ⟨(fun v => if v ∈ A then z v else x₀ v, fun v => if v ∈ B then z v else x₀ v),
      mem_product.2 ⟨mem_agreeOutside.2 fun _ h => by simp [h],
        mem_agreeOutside.2 fun _ h => by simp [h]⟩, funext fun v => ?_⟩
    by_cases hvA : v ∈ A; · simp [hvA]
    by_cases hvB : v ∈ B; · simp [hvA, hvB]
    simp [hvA, hvB, mem_agreeOutside.1 hz v (by simp [hvA, hvB])]
  · rintro ⟨_, _⟩ hp; simp only [mem_product, mem_agreeOutside] at hp
    exact congrArg₂ (· * ·) (hf fun v hv => if hvA : v ∈ A then (by simp [hvA]) else by
        simp [hvA, hp.right v (Finset.disjoint_left.1 hCB (mem_coe.1 hv)), hp.left v hvA])
      (hg fun v hv => by simp [Finset.disjoint_right.1 hAD (mem_coe.1 hv)])

private theorem sum_agreeOutside_biUnion_prod {N : Finset V} {B : V → Finset V}
    (hdisj : (N : Set V).PairwiseDisjoint B) {f : V → (∀ v, X v) → ℝ≥0}
    (hf : ∀ w ∈ N, DependsOn (f w) (B w : Set V)) (x₀ : ∀ v, X v) :
    ∑ y ∈ agreeOutside (N.biUnion B) x₀, ∏ w ∈ N, f w y =
      ∏ w ∈ N, ∑ y ∈ agreeOutside (B w) x₀, f w y := by
  induction N using Finset.induction_on with
  | empty =>
    simp [show agreeOutside (∅ : Finset V) x₀ = {x₀} by ext y; simp [agreeOutside, funext_iff]]
  | insert w s hws ih =>
    have hd : Disjoint (B w) (s.biUnion B) :=
      (Finset.disjoint_biUnion_right (B w) s B).2 fun w' h =>
        hdisj (mem_coe.2 (mem_insert_self w s)) (mem_coe.2 (mem_insert_of_mem h)) fun e =>
          hws (e ▸ h)
    have hdep : DependsOn (fun y => ∏ w' ∈ s, f w' y) ((s.biUnion B : Finset V) : Set V) :=
      fun _ _ h => prod_congr rfl fun w' hw' => hf w' (mem_insert_of_mem hw') fun v hv =>
        h v (mem_coe.2 (mem_biUnion.2 ⟨w', hw', mem_coe.1 hv⟩))
    rw [biUnion_insert, prod_insert hws]; simp_rw [prod_insert hws]
    rw [sum_agreeOutside_union_mul hd hd hd (hf w (mem_insert_self w s)) hdep x₀,
      ih (hdisj.subset (by simp)) (fun w' hw' => hf w' (mem_insert_of_mem hw'))]

private theorem sum_agreeOutside_insert {r : V} {S : Finset V} (hr : r ∉ S)
    (f : (∀ v, X v) → ℝ≥0) (x₀ : ∀ v, X v) :
    ∑ y ∈ agreeOutside (insert r S) x₀, f y =
      ∑ a : X r, ∑ y ∈ agreeOutside S (Function.update x₀ r a), f y := by
  rw [← sum_fiberwise_of_maps_to (s := agreeOutside (insert r S) x₀) (t := univ) (g := fun y => y r)
    fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => sum_congr ?_ fun _ _ => rfl
  ext y; simp only [mem_filter, mem_agreeOutside, mem_insert, not_or]
  exact ⟨fun ⟨hy, ha⟩ v hv => if h : v = r then by subst h; simp [ha] else by
      rw [Function.update_of_ne h]; exact hy v ⟨h, hv⟩,
    fun hy => ⟨fun v ⟨h, hv⟩ => by simpa [Function.update_of_ne h] using hy v hv,
      by simpa using hy r hr⟩⟩
end AgreeOutside

section BranchMsg
variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  (ψ : ∀ v, X v → ℝ≥0) (φ : (u v : V) → X u → X v → ℝ≥0)

private def branchMsg (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ∀ v, X v → ℝ≥0)
    (φ : (u v : V) → X u → X v → ℝ≥0) (x₀ : ∀ v, X v) (u v : V) (b : X v) : ℝ≥0 :=
  ∑ y ∈ agreeOutside (treeBranch G u v) x₀,
    edgePot φ u v (y u) b * subWeight G ψ φ (treeBranch G u v) y

private theorem sum_subWeight_star_erase (hT : G.IsTree) (x₀ : ∀ v, X v) (r : V) {N : Finset V}
    (hN : N ⊆ G.neighborFinset r) (a : X r) :
    ∑ y ∈ agreeOutside (N.biUnion fun w => treeBranch G w r) (Function.update x₀ r a),
        subWeight G ψ φ (insert r (N.biUnion fun w => treeBranch G w r)) y =
      ψ r a * ∏ w ∈ N, branchMsg G ψ φ x₀ w r a := by
  have hdisjN := (treeBranch_neighborFinset_partition hT r).left.subset fun w hw => hN hw
  have hrM : r ∉ N.biUnion (fun w => treeBranch G w r) := by
    simpa using fun w hw => notMem_treeBranch_target hT ((mem_neighborFinset G r w).1 (hN hw)).symm
  have hdep : ∀ w ∈ N, DependsOn (fun y => edgePot φ w r (y w) a *
      subWeight G ψ φ (treeBranch G w r) y) ((treeBranch G w r : Finset V) : Set V) :=
    fun w hw _ _ hyz => by dsimp only; rw [hyz w (mem_coe.2 (mem_treeBranch_self hT
      ((mem_neighborFinset G r w).1 (hN hw)).symm)), dependsOn_subWeight ψ φ _ hyz]
  rw [sum_congr rfl fun y hy => by rw [subWeight_star_split ψ φ hT r hN y,
      show y r = a by simpa using mem_agreeOutside.1 hy r hrM],
    ← mul_sum, sum_agreeOutside_biUnion_prod hdisjN hdep]
  exact congrArg _ (prod_congr rfl fun w hw => sum_agreeOutside_congr (hdep w hw) _ x₀)

private theorem sum_subWeight_branch_erase (hT : G.IsTree) (x₀ : ∀ v, X v) {u v : V}
    (huv : G.Adj u v) (a : X u) :
    ∑ y ∈ agreeOutside ((treeBranch G u v).erase u) (Function.update x₀ u a),
        subWeight G ψ φ (treeBranch G u v) y =
      ψ u a * ∏ w ∈ (G.neighborFinset u).erase v, branchMsg G ψ φ x₀ w u a := by
  simpa [treeBranch_erase_partition hT huv, insert_erase (mem_treeBranch_self hT huv)] using
    sum_subWeight_star_erase ψ φ hT x₀ u (erase_subset v _) a

private theorem branchMsg_eq_bpStep (hT : G.IsTree) (x₀ : ∀ v, X v) {u v : V} (huv : G.Adj u v)
    (b : X v) :
    branchMsg G ψ φ x₀ u v b = ∑ a, ψ u a * edgePot φ u v a b *
      ∏ w ∈ (G.neighborFinset u).erase v, branchMsg G ψ φ x₀ w u a := by
  have hS := insert_erase (mem_treeBranch_self hT huv)
  rw [branchMsg, ← hS, sum_agreeOutside_insert (notMem_erase u _)]
  exact sum_congr rfl fun a _ => by
    rw [sum_congr rfl fun y hy => by rw [hS, show y u = a by
        simpa using mem_agreeOutside.1 hy u (notMem_erase u _)],
      ← mul_sum, sum_subWeight_branch_erase ψ φ hT x₀ huv a]; ring

private theorem bpStep_iterate_eq_branchMsg (hT : G.IsTree) (x₀ : ∀ v, X v)
    (m₀ : (u v : V) → X v → ℝ≥0) :
    ∀ (k : ℕ) ⦃u v : V⦄, G.Adj u v → branchHeight G u v ≤ k →
      ∀ {t : ℕ}, k ≤ t → (bpStep G ψ φ)^[t] m₀ u v = branchMsg G ψ φ x₀ u v := by
  intro k; induction k with
  | zero => intro _ _ _ hh; simp only [branchHeight] at hh; omega
  | succ k ih =>
    intro u v huv hh t ht; obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    funext b; rw [Function.iterate_succ_apply', bpStep, branchMsg_eq_bpStep ψ φ hT x₀ huv b]
    refine sum_congr rfl fun a _ => congrArg _ (prod_congr rfl fun w hw => congrFun (ih
      ((mem_neighborFinset G u w).1 (mem_of_mem_erase hw)).symm
      (by have := branchHeight_lt_of_mem_erase hT huv hw; omega) (t := t') (by omega)) a)

private theorem belief_eq_margin_of_eq_branchMsg (hT : G.IsTree) (m : (u v : V) → X v → ℝ≥0)
    (x : ∀ v, X v) (hm : ∀ u v, G.Adj u v → m u v = branchMsg G ψ φ x u v) (v : V) :
    belief G ψ m v (x v) = margin (pairwiseLaw G ψ φ) {v} x := by
  have hs := sum_subWeight_star_erase ψ φ hT x v (subset_refl _) (x v)
  rw [Function.update_eq_self, (treeBranch_neighborFinset_partition hT v).right,
    insert_erase (mem_univ v)] at hs
  rw [margin_def, show univ.filter (fun y : ∀ w, X w => ∀ w ∈ ({v} : Finset V), y w = x w) =
      agreeOutside (univ.erase v) x by ext y; simp [agreeOutside],
    sum_congr rfl fun y _ => show pairwiseLaw G ψ φ y =
      subWeight G ψ φ univ y by simp [pairwiseLaw, subWeight], hs, belief]
  exact congrArg _ (prod_congr rfl fun u hu =>
    congrFun (hm u v ((mem_neighborFinset G v u).1 hu).symm) (x v))

private theorem edgeBelief_eq_margin_of_eq_branchMsg (hT : G.IsTree) (m : (u v : V) → X v → ℝ≥0)
    (x : ∀ v, X v) (hm : ∀ a b, G.Adj a b → m a b = branchMsg G ψ φ x a b) {u v : V}
    (huv : G.Adj u v) :
    edgeBelief G ψ φ m u v (x u) (x v) = margin (pairwiseLaw G ψ φ) {u, v} x := by
  have hd := Finset.disjoint_left.2 fun z h₁ h₂ => (notMem_treeBranch_iff hT huv).2 h₂ h₁
  have hU : (treeBranch G u v).erase u ∪ (treeBranch G v u).erase v = (univ.erase u).erase v := by
    ext z; simp only [mem_union, mem_erase, mem_univ, and_true]
    by_cases hz : z ∈ treeBranch G u v
    · simp [hz, (notMem_treeBranch_iff hT huv).2.mt (not_not.2 hz),
        show z ≠ v from fun h => notMem_treeBranch_target hT huv (h ▸ hz)]
    · simp [hz, (notMem_treeBranch_iff hT huv).1 hz,
        show z ≠ u from fun h => hz (h.symm ▸ mem_treeBranch_self hT huv)]
  have hfilt : univ.filter (fun y : ∀ w, X w => ∀ w ∈ ({u, v} : Finset V), y w = x w) =
      agreeOutside ((treeBranch G u v).erase u ∪ (treeBranch G v u).erase v) x := by
    rw [hU]; ext y; simp only [mem_filter, mem_univ, true_and, mem_agreeOutside, mem_erase,
      mem_insert, mem_singleton, and_true, not_and, not_not, forall_eq_or_imp, forall_eq]
    exact ⟨fun ⟨hu, hv⟩ w hw => if h : w = v then h ▸ hv else hw h ▸ hu,
      fun h => ⟨h u fun _ => rfl, h v fun h' => absurd rfl h'⟩⟩
  have hterm : ∀ y ∈ agreeOutside ((treeBranch G u v).erase u ∪ (treeBranch G v u).erase v) x,
      pairwiseLaw G ψ φ y = edgePot φ u v (x u) (x v) *
        (subWeight G ψ φ (treeBranch G u v) y * subWeight G ψ φ (treeBranch G v u) y) := by
    intro y hy; have hy' : ∀ w ∈ ({u, v} : Finset V), y w = x w := (mem_filter.1 (hfilt ▸ hy)).right
    rw [pairwiseLaw_edge_split ψ φ hT huv y, hy' u (by simp), hy' v (by simp), mul_assoc]
  have hs := fun {a b : V} (hab : G.Adj a b) => by
    simpa using sum_subWeight_branch_erase ψ φ hT x hab (x a)
  rw [margin_def, hfilt, sum_congr rfl hterm, ← mul_sum,
    sum_agreeOutside_union_mul (hd.mono (erase_subset _ _) (erase_subset _ _))
      (hd.mono_right (erase_subset _ _)) (hd.mono_left (erase_subset _ _))
      (dependsOn_subWeight ψ φ _) (dependsOn_subWeight ψ φ _) x, hs huv, hs huv.symm, edgeBelief,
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
    bpStep_iterate_eq_branchMsg ψ φ hT x m₀ G.diam huv (branchHeight_le_diam hT huv) ht
  refine ⟨fun v x => belief_eq_margin_of_eq_branchMsg ψ φ hT _ x (hm x) v,
    fun u v huv x => edgeBelief_eq_margin_of_eq_branchMsg ψ φ hT _ x (hm x) huv,
    fun m₁ s hs u v huv => funext fun b => ?_⟩
  let ψ' := fun v => Option.elim' 0 (ψ v)
  let φ' := fun u v => Option.elim' (fun _ => 0) fun a => Option.elim' 0 (φ u v a)
  have h1 := bpStep_iterate_eq_branchMsg ψ' φ' hT (fun _ => none)
    (fun u v => Option.elim' 0 (m₁ u v)) G.diam huv (branchHeight_le_diam hT huv) hs
  have h2 := bpStep_iterate_eq_branchMsg ψ' φ' hT (fun _ => none)
    (fun u v => Option.elim' 0 (m₀ u v)) G.diam huv (branchHeight_le_diam hT huv) ht
  simpa [ψ', φ', bpStep_iterate_option] using congrFun (h1.trans h2.symm) (some b)
end TreeBPExact

/-! ### Concrete checks and sharpness examples -/

section Checks
private theorem diam_pathGraph_three : (pathGraph 3).diam = 2 := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hd : ∀ v : Fin 3, (pathGraph 3).dist v 1 ≤ 1 := fun v => by
    fin_cases v
    exacts [(pathGraph 3).dist_le (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1).toWalk,
      by simp, (pathGraph 3).dist_le (by simp [pathGraph_adj] : (pathGraph 3).Adj 2 1).toWalk]
  obtain ⟨a, b, hab⟩ := (pathGraph 3).exists_dist_eq_diam
  have := hT.connected.dist_triangle (u := a) (v := 1) (w := b)
  have ha := hd a; have hb := hd b; rw [dist_comm] at hb
  have h1 := hT.connected.one_lt_dist_of_ne_of_not_adj (u := (0 : Fin 3)) (v := 2) (by decide)
    (by simp [pathGraph_adj])
  have h2 := (pathGraph 3).dist_le_diam (u := 0) (v := 2)
    (connected_iff_ediam_ne_top.1 hT.connected); omega

/-- Zero-margin path `0 — 1 — 2`: normalized globally Markov law with `margin p {1} x = 0` at
`x 1 = true` satisfies the division-free factorization everywhere. -/
example :
    let G := pathGraph 3
    let p : (Fin 3 → Bool) → ℝ≥0 := fun y => if y 1 = false then (1 / 4 : ℝ≥0) else 0
    (∑ x, p x = 1) ∧ margin p {1} (fun _ => true) = 0 ∧
      ∀ x, p x * ∏ v, margin p {v} x ^ (G.degree v - 1) =
        (∏ e ∈ G.edgeFinset, margin p e.toFinset x) *
          ∏ v ∈ univ.filter (fun v => G.degree v = 0), margin p {v} x := by
  intro G p
  have hp : ∑ x, p x = 1 := by
    have h4 : (∑ x : Fin 3 → Bool, if x 1 = false then (1 : ℕ) else 0) = 4 := by decide
    rw [show ∑ x : Fin 3 → Bool, p x = (4 : ℕ) * (1 / 4 : ℝ≥0) by
      rw [← h4, Nat.cast_sum, sum_mul]
      exact sum_congr rfl fun x _ => by simp only [p]; split_ifs <;> norm_num]; norm_num
  have hM : G.IsGlobalMarkov p := (factorizes_of_clique (C₀ := {1}) (by simp)
    fun _ _ h => by simp [p, h 1 (by simp)]).isGlobalMarkov
  refine ⟨hp, ?_, fun x => margin_mul_prod_pow_eq_prod (isAcyclic_pathGraph 3) hp hM x⟩
  rw [margin_def]; exact sum_eq_zero fun y hy => by
    simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hy; simp [p, hy]

/-- Normalization (`∑ x, p x = 1`) cannot be dropped from `margin_mul_prod_pow_eq_prod`: on two
isolated binary vertices, `p ≡ 1` is globally Markov for `⊥`, yet `1 ≠ 4`. -/
example :
    let G : SimpleGraph (Fin 2) := ⊥
    let p : (Fin 2 → Bool) → ℝ≥0 := fun _ => 1
    G.IsAcyclic ∧ G.IsGlobalMarkov p ∧
      p (fun _ => false) * ∏ v, margin p {v} (fun _ => false) ^ (G.degree v - 1) ≠
        (∏ e ∈ G.edgeFinset, margin p e.toFinset (fun _ => false)) *
          ∏ v ∈ univ.filter (fun v => G.degree v = 0), margin p {v} (fun _ => false) := by
  intro G p
  refine ⟨isAcyclic_bot,
    (factorizes_of_clique (C₀ := ∅) (by simp) fun _ _ _ => rfl).isGlobalMarkov, ?_⟩
  have hm : ∀ v : Fin 2, margin p {v} (fun _ => false) = 2 := fun v => by
    rw [margin_const]; simp [show #(univ.filter fun y : Fin 2 → Bool => y v = false) = 2 by
      revert v; decide]
  simp only [G, p, hm, edgeFinset_bot, prod_empty, one_mul, show ∀ v : Fin 2,
      (⊥ : SimpleGraph (Fin 2)).degree v = 0 by decide, Nat.zero_sub, pow_zero, prod_const_one,
    mul_one, filter_true, prod_const, card_univ, Fintype.card_fin]; norm_num

/-- Acyclicity cannot be dropped from `margin_mul_prod_pow_eq_prod`, even for strictly positive
normalized laws: on the triangle `⊤ : SimpleGraph (Fin 3)`, a positive parity-tilted law fails the
tree factorization identity (`3/128 ≠ 2/128`). -/
example :
    let G : SimpleGraph (Fin 3) := ⊤
    let p : (Fin 3 → Bool) → ℝ≥0 := fun y =>
      if xor (xor (y 0) (y 1)) (y 2) = false then (3 / 16 : ℝ≥0) else (1 / 16 : ℝ≥0)
    (∀ x, 0 < p x) ∧ (∑ x, p x = 1) ∧ G.IsGlobalMarkov p ∧
      p (fun _ => false) * ∏ v, margin p {v} (fun _ => false) ^ (G.degree v - 1) ≠
        (∏ e ∈ G.edgeFinset, margin p e.toFinset (fun _ => false)) *
          ∏ v ∈ univ.filter (fun v => G.degree v = 0), margin p {v} (fun _ => false) := by
  intro G p
  let w : (Fin 3 → Bool) → ℕ := fun y => if xor (xor (y 0) (y 1)) (y 2) = false then 3 else 1
  let S (A : Finset (Fin 3)) : ℕ := ∑ y ∈ univ.filter (fun y => ∀ v ∈ A, y v = false), w y
  have hm : ∀ A, margin p A (fun _ => false) = (S A : ℝ≥0) * (1 / 16) := fun A => by
    rw [margin_def, Nat.cast_sum, sum_mul]
    exact sum_congr (by ext y; simp) fun y _ => by simp only [p, w]; split_ifs <;> norm_num
  have hS : S ∅ = 16 ∧ (∀ v : Fin 3, S {v} = 8) ∧ ∀ e ∈ G.edgeFinset, S e.toFinset = 4 := by decide
  refine ⟨fun x => by simp only [p]; split_ifs <;> norm_num,
    by have h := hm ∅; rw [margin_empty, hS.left] at h; rw [h]; norm_num,
    (factorizes_top (p := p)).isGlobalMarkov, ?_⟩
  have hE : (∀ v : Fin 3, G.degree v = 2) ∧ #G.edgeFinset = 3 ∧
      univ.filter (fun v : Fin 3 => G.degree v = 0) = ∅ := by decide
  have he : ∀ e ∈ G.edgeFinset, margin p e.toFinset (fun _ => false) = (1 / 4 : ℝ≥0) :=
    fun e he => by rw [hm, hS.right.right e he]; norm_num
  rw [hE.right.right, prod_empty, mul_one, prod_congr rfl he, prod_const, hE.right.left]
  simp only [hm, hS.right.left, hE.left, prod_const, card_univ, Fintype.card_fin, p,
    Bool.xor_false, ↓reduceIte]; norm_num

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
    simp [belief, bpStep, edgePot, hN.left, ψ, φ, m₀]; norm_num
  have hb2 : belief G ψ ((bpStep G ψ φ)^[2] m₀) 0 (x0 0) = margin (pairwiseLaw G ψ φ) {0} x0 :=
    (belief_bpStep_iterate_eq_margin (isTree_pathGraph_add_one 2) ψ φ m₀
      diam_pathGraph_three.le).left 0 x0
  have hm0 : margin (pairwiseLaw G ψ φ) {0} x0 = 18 := hb2.symm.trans (by
    simp [Function.iterate_succ_apply', belief, bpStep, edgePot, hN.left, hN.right, ψ, φ, m₀, x0]
    norm_num)
  refine ⟨diam_pathGraph_three, hb1f,
    by simp [belief, bpStep, edgePot, hN.left, ψ, φ, m₀]; norm_num, hm0,
    by rw [hm0]; dsimp [x0]; rw [hb1f]; norm_num, hb2⟩

/-- One-vertex tree (`G.diam = 0`, `t = 0`): belief at `0` equals `ψ 0` and the margin. -/
example (ψ : Fin 1 → Bool → ℝ≥0) (φ : Fin 1 → Fin 1 → Bool → Bool → ℝ≥0)
    (m₀ : Fin 1 → Fin 1 → Bool → ℝ≥0) (x : Fin 1 → Bool) :
    let G : SimpleGraph (Fin 1) := ⊥
    G.diam = 0 ∧ belief G ψ ((bpStep G ψ φ)^[0] m₀) 0 (x 0) = ψ 0 (x 0) ∧
      belief G ψ ((bpStep G ψ φ)^[0] m₀) 0 (x 0) = margin (pairwiseLaw G ψ φ) {0} x := by
  intro G
  exact ⟨by simp [G], by simp [G, belief],
    (belief_bpStep_iterate_eq_margin IsTree.of_subsingleton ψ φ m₀ (by simp [G])).left 0 x⟩

/-- Zero edge potentials are handled without division: if `φ 0 1 ≡ 0` on `pathGraph 3`, then
`pairwiseLaw` and every vertex belief after two steps vanish identically. -/
example (ψ : Fin 3 → Bool → ℝ≥0) (m₀ : Fin 3 → Fin 3 → Bool → ℝ≥0) (v : Fin 3) (x : Fin 3 → Bool) :
    let G := pathGraph 3
    let φ : Fin 3 → Fin 3 → Bool → Bool → ℝ≥0 := fun u w _ _ => if u = 0 ∧ w = 1 then 0 else 1
    pairwiseLaw G ψ φ x = 0 ∧ belief G ψ ((bpStep G ψ φ)^[2] m₀) v (x v) = 0 := by
  intro G φ
  have hpw : ∀ y, pairwiseLaw G ψ φ y = 0 := fun y => by
    rw [pairwiseLaw, mul_eq_zero]
    exact Or.inr (Finset.prod_eq_zero (mem_univ (0 : Fin 3))
      (Finset.prod_eq_zero (by decide : (1 : Fin 3) ∈ G.neighborFinset 0) (by simp [φ])))
  refine ⟨hpw x, by
    rw [(belief_bpStep_iterate_eq_margin (isTree_pathGraph_add_one 2) ψ φ m₀
      diam_pathGraph_three.le).left v x, margin_def]
    exact sum_eq_zero fun y _ => hpw y⟩
end Checks
end TauCeti.GraphicalModel
