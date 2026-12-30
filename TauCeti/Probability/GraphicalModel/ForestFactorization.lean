/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Probability.GraphicalModel.UndirectedMarkov
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Probability.GraphicalModel.Factorization

/-!
# Forest factorization of a globally Markov law

Every normalized globally Markov law on a finite forest factors into its edge margins divided by
powers of its vertex margins. Stated in division-free form with natural-number exponents, the
identity handles zero margins and isolated vertices uniformly without positivity or connectedness
assumptions.

## Main statements

* `TauCeti.GraphicalModel.margin_mul_prod_pow_eq_prod`: division-free forest factorization of a
  normalized globally Markov law.

## References

* M. Mézard and A. Montanari, *Information, Physics, and Computation*, Oxford University Press,
  2009, Chapter 14, Theorem 14.1.
* M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Foundations and Trends in Machine Learning 1 (2008), Section 2.5.1.
-/

public section
noncomputable section

open Finset SimpleGraph
open scoped NNReal
namespace TauCeti.GraphicalModel

section PathClosed
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private def IsPathClosed (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ W → b ∈ W → ∀ p : G.Walk a b, p.IsPath → ∀ z ∈ p.support, z ∈ W

variable [G.LocallyFinite]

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
end PathClosed

section ForestFactorization
variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V} [DecidableRel G.Adj] {p : (∀ v, X v) → ℝ≥0}

private def ForestEq (G : SimpleGraph V) [DecidableRel G.Adj] (p : (∀ v, X v) → ℝ≥0)
    (W : Finset V) (x : ∀ v, X v) : Prop :=
  margin p W x * ∏ w ∈ W, margin p {w} x ^ (#(G.neighborFinset w ∩ W) - 1) =
    (∏ e ∈ G.edgeFinset with e.toFinset ⊆ W, margin p e.toFinset x) *
      ∏ w ∈ W with #(G.neighborFinset w ∩ W) = 0, margin p {w} x

private theorem forest_factor_isolated (hp : ∑ y, p y = 1) (hM : G.IsGlobalMarkov p)
    {W : Finset V} (hW : IsPathClosed G W) {v : V}
    (hnb : G.neighborFinset v ∩ W = ∅) (x : ∀ v, X v) (ih : ForestEq G p (W.erase v) x) :
    ForestEq G p W x := by
  by_cases hv : v ∈ W; swap; · exact erase_eq_of_notMem hv ▸ ih
  have hnot : ∀ w ∈ W, ¬G.Adj v w := fun w hw hadj =>
    notMem_empty w (hnb ▸ mem_inter.2 ⟨(mem_neighborFinset G v w).2 hadj, hw⟩)
  have hci := condIndep_iff.1 ((isGlobalMarkov_def.1 hM) (isSep_erase ∅ hW hv (by simp [hnb]))) x
  simp only [margin_empty, hp, one_mul, union_empty, singleton_union, insert_erase hv] at hci
  have hrest : ∀ w ∈ W.erase v, G.neighborFinset w ∩ W.erase v = G.neighborFinset w ∩ W :=
    fun w hw => by
      rw [inter_erase, erase_eq_of_notMem (by simp [adj_comm, hnot w (mem_of_mem_erase hw)])]
  have hedges : (G.edgeFinset.filter fun e => e.toFinset ⊆ W) =
      G.edgeFinset.filter fun e => e.toFinset ⊆ W.erase v := by
    rw [G.filter_edgeFinset_subset_eq_union_erase hv, hnb, image_empty, union_empty]
  have hiso : (W.filter fun w => #(G.neighborFinset w ∩ W) = 0) =
      insert v ((W.erase v).filter fun w => #(G.neighborFinset w ∩ W.erase v) = 0) := by
    ext w; simp only [mem_filter, mem_insert, mem_erase]
    exact ⟨fun ⟨hw, h0⟩ => if hwv : w = v then Or.inl hwv else
        Or.inr ⟨⟨hwv, hw⟩, (hrest w (mem_erase.2 ⟨hwv, hw⟩)).symm ▸ h0⟩, by
      rintro (rfl | ⟨⟨hwv, hw⟩, h0⟩)
      exacts [⟨hv, by simp [hnb]⟩, ⟨hw, hrest w (mem_erase.2 ⟨hwv, hw⟩) ▸ h0⟩]⟩
  rw [ForestEq, hci, ← mul_prod_erase W _ hv, hnb, card_empty, pow_zero, one_mul,
    prod_congr rfl fun w hw => by rw [← hrest w hw], hedges, hiso, prod_insert (by simp),
    mul_assoc, ih]; ring

private theorem forest_factor_leaf (hM : G.IsGlobalMarkov p) {W : Finset V} (hW : IsPathClosed G W)
    {v u : V} (hnb : G.neighborFinset v ∩ W = {u}) (x : ∀ v, X v)
    (ih : ForestEq G p (W.erase v) x) : ForestEq G p W x := by
  by_cases hv : v ∈ W; swap; · exact erase_eq_of_notMem hv ▸ ih
  have ⟨hvu, huW⟩ : G.Adj v u ∧ u ∈ W := by simpa using (by simp [hnb] : u ∈ G.neighborFinset v ∩ W)
  have hu_mem : u ∈ W.erase v := mem_erase.2 ⟨hvu.ne', huW⟩
  rw [ForestEq, G.filter_edgeFinset_subset_eq_union_erase hv, hnb, image_singleton, union_singleton,
    prod_insert (by simp [Sym2.toFinset_mk_eq, insert_subset_iff])]
  rcases eq_or_ne (margin p {u} x) 0 with hu0 | hu0
  · rw [margin_eq_zero_of_subset (singleton_subset_iff.2 huW) hu0, zero_mul,
      margin_eq_zero_of_subset (by simp [Sym2.toFinset_mk_eq]) hu0, zero_mul, zero_mul]
  · have hu_card : #(G.neighborFinset u ∩ W.erase v) + 1 = #(G.neighborFinset u ∩ W) := by
      rw [inter_erase, card_erase_add_one (mem_inter.2 ⟨(mem_neighborFinset G u v).2 hvu.symm, hv⟩)]
    have hrest : ∀ w ∈ (W.erase v).erase u,
        G.neighborFinset w ∩ W.erase v = G.neighborFinset w ∩ W := fun w hw => by
      rw [inter_erase, erase_eq_of_notMem]
      intro hmem; apply (mem_erase.1 hw).left
      have hvw : G.Adj v w := ((mem_neighborFinset G w v).1 (mem_inter.1 hmem).left).symm
      exact mem_singleton.1 (hnb ▸ mem_inter.2 ⟨(mem_neighborFinset G v w).2 hvw,
        mem_of_mem_erase (mem_of_mem_erase hw)⟩)
    have hiso : ((W.erase v).filter fun w => #(G.neighborFinset w ∩ W.erase v) = 0).erase u =
        W.filter fun w => #(G.neighborFinset w ∩ W) = 0 := by
      ext w; simp only [mem_erase, mem_filter]
      by_cases hwu : w = u; · subst hwu; simp [← hu_card]
      by_cases hwv : w = v; · subst hwv; simp [hnb]
      have hr := fun hw => hrest w (mem_erase.2 ⟨hwu, mem_erase.2 ⟨hwv, hw⟩⟩)
      exact ⟨fun ⟨_, ⟨_, hw⟩, h0⟩ => ⟨hw, hr hw ▸ h0⟩,
        fun ⟨hw, h0⟩ => ⟨hwu, ⟨hwv, hw⟩, (hr hw).symm ▸ h0⟩⟩
    have hci := condIndep_iff.1 ((isGlobalMarkov_def.1 hM)
      (isSep_erase {u} hW hv (by simp [hnb]))) x
    rw [singleton_union, insert_erase hv, union_eq_left.2 (singleton_subset_iff.2 huW),
      show ({v} ∪ {u} : Finset V) = s(v, u).toFinset by simp [Sym2.toFinset_mk_eq],
      union_eq_left.2 (singleton_subset_iff.2 hu_mem)] at hci
    let R := ∏ w ∈ (W.erase v).erase u, margin p {w} x ^ (#(G.neighborFinset w ∩ W.erase v) - 1)
    have hpow_eq : (∏ w ∈ W, margin p {w} x ^ (#(G.neighborFinset w ∩ W) - 1)) =
        margin p {u} x ^ #(G.neighborFinset u ∩ W.erase v) * R := by
      rw [← mul_prod_erase W _ hv, hnb, card_singleton, Nat.sub_self, pow_zero, one_mul,
        ← mul_prod_erase (W.erase v) _ hu_mem, ← hu_card, Nat.add_sub_cancel,
        prod_congr rfl fun w hw => by rw [← hrest w hw]]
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
    (hM : G.IsGlobalMarkov p) (x : ∀ v, X v) {W : Finset V} (hW : IsPathClosed G W) :
    ForestEq G p W x := by
  induction hn : #W generalizing W with
  | zero => rw [ForestEq, Finset.card_eq_zero.1 hn]; simp [hp]
  | succ k ih =>
    obtain ⟨v, hv, hdeg⟩ := hG.exists_card_neighborFinset_inter_le_one
      (Finset.card_pos.1 (show 0 < #W by omega))
    have ih' := ih (isPathClosed_erase hW hdeg) (by rw [card_erase_of_mem hv, hn]; omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg with h0 | h1
    · exact forest_factor_isolated hp hM hW (Finset.card_eq_zero.1 h0) x ih'
    · obtain ⟨u, hnb⟩ := Finset.card_eq_one.1 h1; exact forest_factor_leaf hM hW hnb x ih'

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
    forest_factor_pathClosed hG hp hM x (W := univ) fun _ _ _ _ _ _ _ _ => mem_univ _
end ForestFactorization

/-! ### Concrete checks -/

section Checks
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
  have hM : G.IsGlobalMarkov p := (factorizes_of_isClique (C := {1}) (by simp)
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
    (factorizes_of_isClique (C := ∅) (by simp) fun _ _ _ => rfl).isGlobalMarkov, ?_⟩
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
end Checks
end TauCeti.GraphicalModel
