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
The running-minimum tree `CompTree.scanMin` gives the matching upper bound for rank zero in
`isComparisonComplexity_min`.

## References

* Jeff Erickson, *Algorithms*, lecture notes, Lecture 12, "Lower Bounds", §12.6
  (revision of Fall 2013).
* Carnegie Mellon University, *Algorithms* (15-451), Fall 2011, Lecture 6, Claims 6.3 and 6.4:
  source of the lower-bound argument, stated for the maximum when `n` is a power of two.
-/

public section

namespace TauCeti
namespace CompTree

variable {n : ℕ}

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

/-- Starting with candidate `a`, compare the current smaller item with each item in the list. -/
def scanMin (a : Fin n) : List (Fin n) → CompTree n (Fin n)
  | [] => .leaf a
  | b :: bs => .node a b (scanMin a bs) (scanMin b bs)

/-- With no remaining items, `scanMin` returns the current candidate. -/
@[simp]
theorem scanMin_nil (a : Fin n) : scanMin a [] = .leaf a := by rw [scanMin]

/-- With another item to inspect, `scanMin` compares it with the current candidate. -/
@[simp]
theorem scanMin_cons (a b : Fin n) (bs : List (Fin n)) :
    scanMin a (b :: bs) = .node a b (scanMin a bs) (scanMin b bs) := by
  rw [scanMin]

/-- The depth of `scanMin` is bounded by the number of items still to inspect. -/
theorem depth_scanMin_le (a : Fin n) (bs : List (Fin n)) :
    (scanMin a bs).depth ≤ bs.length := by
  induction bs generalizing a with
  | nil => simp only [scanMin_nil, depth_leaf, List.length_nil, le_refl]
  | cons b bs ih =>
    simp only [scanMin_cons, depth_node, List.length_cons]
    exact Nat.succ_le_succ (max_le (ih a) (ih b))

/-- The index returned by `scanMin` is one of its candidates. -/
theorem eval_scanMin_mem {β : Type*} [LinearOrder β]
    (a : Fin n) (bs : List (Fin n)) (x : Fin n → β) :
    (scanMin a bs).eval x ∈ a :: bs := by
  induction bs generalizing a with
  | nil => simp only [scanMin_nil, eval_leaf, List.mem_singleton]
  | cons b bs ih =>
    simp only [scanMin_cons, eval_node]
    split_ifs
    · exact ((List.sublist_cons_self b bs).cons_cons a).subset (ih a)
    · exact List.mem_cons_of_mem a (ih b)

/-- The value selected by `scanMin` is at most that of any candidate. -/
theorem eval_scanMin_le {β : Type*} [LinearOrder β]
    (a : Fin n) (bs : List (Fin n)) (x : Fin n → β) :
    ∀ b ∈ a :: bs, x ((scanMin a bs).eval x) ≤ x b := by
  induction bs generalizing a with
  | nil => simp only [scanMin_nil, eval_leaf, List.mem_singleton, forall_eq, le_refl]
  | cons b bs ih =>
    intro c hc
    simp only [scanMin_cons, eval_node]
    split_ifs with h
    · rcases List.mem_cons.mp hc with hc | hc
      · exact ih a _ (List.mem_cons.mpr (Or.inl hc))
      rcases List.mem_cons.mp hc with hc | hc
      · subst c
        exact (ih a _ (List.mem_cons_self ..)).trans h.le
      exact ih a _ (List.mem_cons_of_mem _ hc)
    · rcases List.mem_cons.mp hc with hc | hc
      · subst c
        exact (ih b _ (List.mem_cons_self ..)).trans (le_of_not_gt h)
      exact ih b _ hc

end CompTree

/-- Finding the item of rank zero among `n` items takes exactly `n - 1` comparisons in the
worst case, provided there is at least one item. See Erickson, Lecture 12, §12.6 for the
dual formulation of finding the maximum. -/
theorem isComparisonComplexity_min {n : ℕ} (hn : 0 < n) :
    IsComparisonComplexity (Set.univ : Set (Equiv.Perm (Fin n)))
      (fun σ a => σ a = ⟨0, hn⟩) (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    let bs := (List.finRange n).map Fin.succ
    refine ⟨⟨CompTree.scanMin 0 bs, ?_, ?_⟩, ?_⟩
    · rw [CompTree.solves_iff]
      intro σ _
      apply Fin.le_zero_iff.mp
      have hmem : σ.symm 0 ∈ 0 :: bs := by
        rw [← List.finRange_succ]
        exact List.mem_finRange _
      simpa only [Equiv.apply_symm_apply] using CompTree.eval_scanMin_le 0 bs (⇑σ) _ hmem
    · simpa [bs] using CompTree.depth_scanMin_le 0 bs
    · intro t ht
      exact ⟨Equiv.refl _, Set.mem_univ _, ht.pred_le_cost _⟩

end TauCeti
