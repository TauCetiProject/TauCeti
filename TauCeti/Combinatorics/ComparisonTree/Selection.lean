/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.ComparisonTree.Complexity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Data.Fintype.Sort

/-!
# Selection in comparison trees

Drawing on `CompTree.Solves` and `SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one`,
`CompTree.Solves.exists_pred_le_cost` bounds the cost of selecting a fixed rank. The comparisons
made on a ranking must connect the items: otherwise one can move a component across the others
without changing the output item, but changing its rank.
-/

public section

namespace TauCeti.CompTree

variable {n : ℕ}

/-- The comparisons along the evaluation on `x` give a graph with at most `t.cost x` edges.
Agreement on those edges suffices to reproduce the output. -/
theorem exists_comparison_certificate {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    (t : CompTree n α) (x : Fin n → β) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ t.cost x ∧
      ∀ y : Fin n → γ, (∀ i j, G.Adj i j → (x i < x j ↔ y i < y j)) → t.eval y = t.eval x := by
  classical
  induction t with
  | leaf a => exact ⟨⊥, by simp, fun _ _ => by simp only [eval_leaf]⟩
  | node i j l r ihl ihr =>
    let s := if x i < x j then l else r
    have hs : ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ s.cost x ∧
        ∀ y : Fin n → γ, (∀ a b, G.Adj a b → (x a < x b ↔ y a < y b)) →
          s.eval y = s.eval x := by
      by_cases h : x i < x j <;> simp only [s, h, ite_true, ite_false] <;> assumption
    obtain ⟨G, hcard, hG⟩ := hs
    let E := SimpleGraph.edge i j
    refine ⟨G ⊔ E, ?_, ?_⟩
    · have hE : E.edgeSet.ncard ≤ 1 :=
        (Set.ncard_le_ncard SimpleGraph.edgeSet_edge_subset).trans_eq (Set.ncard_singleton _)
      have hcost : (node i j l r).cost x = s.cost x + 1 := by
        by_cases h : x i < x j <;> simp only [s, cost_node, h, ite_true, ite_false]
      rw [SimpleGraph.edgeSet_sup, hcost]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hcard hE)
    · intro y hy
      have hxy : x i < x j ↔ y i < y j := by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact hy i j (Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hij⟩))
      have he := hG y fun a b hab => hy a b (Or.inl hab)
      by_cases h : x i < x j
      · simpa only [s, eval_node, ite_eq_left h, ite_eq_left (hxy.mp h)] using he
      · simpa only [s, eval_node, ite_eq_right h, ite_eq_right (mt hxy.mpr h)] using he

/-- A graph that certifies the output on `σ` of a tree selecting rank `k` is connected: otherwise
reranking a component would preserve the output item but change its rank. -/
theorem Solves.connected_of_comparison_certificate {t : CompTree n (Fin n)} {k : Fin n}
    (ht : t.Solves Set.univ (fun σ i => σ i = k)) (σ : Equiv.Perm (Fin n))
    {G : SimpleGraph (Fin n)}
    (hG : ∀ τ : Equiv.Perm (Fin n), (∀ i j, G.Adj i j → (σ i < σ j ↔ τ i < τ j)) →
      t.eval ⇑τ = t.eval ⇑σ) :
    G.Connected := by
  classical
  let a := t.eval ⇑σ
  -- Sort the lexicographic keys, preserving the original order within either block.
  have hblock (b : Fin n → Bool) (hb : ∀ i j, G.Adj i j → b i = b j) :
      ∃ τ : Equiv.Perm (Fin n), τ a = k ∧ ∀ i j,
        (τ i < τ j) ↔ b i < b j ∨ (b i = b j ∧ σ i < σ j) := by
    let f (i : Fin n) : Lex (Bool × Fin n) := toLex (b i, σ i)
    have hf : Function.Injective f :=
      fun _ _ h => σ.injective (congrArg Prod.snd (toLex.injective h))
    obtain ⟨p, hp, _⟩ := Equiv.Perm.existsUnique_strictMono_comp hf
    have hrank (i j : Fin n) :
        (p.symm i < p.symm j) ↔ b i < b j ∨ (b i = b j ∧ σ i < σ j) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, f, Prod.Lex.toLex_lt_toLex] using
        (hp.lt_iff_lt (a := p.symm i) (b := p.symm j)).symm
    have heval : t.eval ⇑p.symm = a := hG p.symm fun i j h => by
      rw [hrank, hb i j h]
      simp only [lt_irrefl, false_or, true_and]
    exact ⟨p.symm, heval ▸ solves_iff.mp ht p.symm (Set.mem_univ _), hrank⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨a, ?_⟩
  intro j
  by_contra hj
  let b (i : Fin n) := decide (G.Reachable a i)
  have ha : b a = true := decide_eq_true SimpleGraph.Reachable.rfl
  have hb : b j = false := decide_eq_false hj
  have hedges (i j : Fin n) (hij : G.Adj i j) : b i = b j :=
    decide_eq_decide.mpr ⟨fun h => h.trans hij.reachable, fun h => h.trans hij.symm.reachable⟩
  obtain ⟨τ, hτk, hτ⟩ := hblock b hedges
  obtain ⟨υ, hυk, hυ⟩ := hblock (fun i => !(b i)) fun i j h => congrArg not (hedges i j h)
  -- Moving the output component to the end strictly enlarges the set of items before it.
  have hlt : υ ⁻¹' Set.Iio k ⊂ τ ⁻¹' Set.Iio k := by
    refine Set.ssubset_iff_exists.mpr ⟨?_, j, ?_, ?_⟩
    · intro i hi
      have hia : υ i < υ a := hυk.symm ▸ hi
      have hit : τ i < τ a := (hτ i a).mpr (by
        cases h : b i
        · exact .inl (Bool.lt_iff.mpr ⟨rfl, ha⟩)
        · refine .inr ⟨ha.symm, ?_⟩
          simpa only [hυ, h, ha, lt_irrefl, false_or, true_and] using hia)
      exact hτk ▸ hit
    · have hja : τ j < τ a := (hτ j a).mpr (Or.inl (by rw [hb, ha]; exact Bool.false_lt_true))
      exact hτk ▸ hja
    · intro hjυ
      have hja : υ j < υ a := hυk.symm ▸ hjυ
      simp [hυ, hb, ha, Bool.lt_iff] at hja
  have hn (p : Equiv.Perm (Fin n)) : (p ⁻¹' Set.Iio k).ncard = (Set.Iio k).ncard :=
    Set.ncard_preimage_of_injective_subset_range p.injective
      (by rw [p.range_eq_univ]; exact Set.subset_univ _)
  exact (Set.ncard_lt_ncard hlt).ne ((hn υ).trans (hn τ).symm)

/-- A comparison tree that selects the item of rank `k` on every ranking makes at least
`n - 1` comparisons on every ranking. -/
theorem Solves.pred_le_cost {t : CompTree n (Fin n)} {k : Fin n}
    (ht : t.Solves Set.univ (fun σ i => σ i = k)) (σ : Equiv.Perm (Fin n)) :
    n - 1 ≤ t.cost σ := by
  obtain ⟨G, hcard, hG⟩ := t.exists_comparison_certificate (γ := Fin n) (⇑σ)
  have hc : G.Connected := ht.connected_of_comparison_certificate σ (fun τ hτ => hG τ hτ)
  have hn : n ≤ G.edgeSet.ncard + 1 := by
    simpa only [Nat.card_fin, Nat.card_coe_set_eq] using hc.card_vert_le_card_edgeSet_add_one
  omega

/-- A comparison tree that selects the item of rank `k` on every ranking makes at least
`n - 1` comparisons on some ranking. When `n = 0` there is no such rank. -/
theorem Solves.exists_pred_le_cost {t : CompTree n (Fin n)} {k : Fin n}
    (ht : t.Solves Set.univ (fun σ i => σ i = k)) :
    ∃ σ : Equiv.Perm (Fin n), n - 1 ≤ t.cost σ :=
  ⟨Equiv.refl _, ht.pred_le_cost _⟩

end TauCeti.CompTree
