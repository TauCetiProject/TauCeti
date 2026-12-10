/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Combinatorics.SetFamily.Shatter

/-!
# The order property, half-graphs and neighbourhood traces

A graph `G` has the `k`-order property when there are vertices `a 0, ..., a (k - 1)` and
`b 0, ..., b (k - 1)`, not necessarily distinct, with `a i ~ b j` and `¬ a j ~ b i` whenever
`i < j`. The half-graph of size `k` has this pattern on `2 k` distinct vertices. For a graph
without the `k`-order property, the neighbourhood traces on a finite set `A` form a family of
VC dimension less than `k`. The Sauer-Shelah lemma then bounds the number of traces by a
polynomial in `#A`.

## Main definitions

* `SimpleGraph.HasOrderProperty G k`: `G` has the `k`-order property.
* `SimpleGraph.halfGraph k`: the half-graph on `Fin k ⊕ Fin k`, where `inl i ~ inr j` exactly
  when `i < j`.
* `SimpleGraph.neighborTraces G A`: the subsets `{a ∈ A | G.Adj b a}` of a finite set `A`, for
  `b` a vertex of the whole graph.

## Main statements

* `SimpleGraph.HasOrderProperty.mono`: the `l`-order property implies the `k`-order property for
  `k ≤ l`.
* `SimpleGraph.HasOrderProperty.map`, `SimpleGraph.HasOrderProperty.of_induce`: the order property
  passes from a graph to a graph that it embeds into, so from an induced subgraph to the graph.
* `SimpleGraph.hasOrderProperty_halfGraph`: the half-graph of size `k` has the `k`-order property.
* `SimpleGraph.HasOrderProperty.of_shatters`: a set `s` shattered by the neighbourhood traces gives
  the `#s`-order property.
* `SimpleGraph.card_neighborTraces_le`: without the `k`-order property, a finite set `A` has at
  most `∑ i < k, (#A).choose i` neighbourhood traces.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551-1585: Definition 2.3 (the order property) and Claim 2.6 (the trace bound).
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) {G' : SimpleGraph W} {k l : ℕ}

/-- A graph has the `k`-order property when there are `a b : Fin k → V` with `a i ~ b j` and
`¬ a j ~ b i` whenever `i < j`. The vertices need not be distinct. -/
def HasOrderProperty (k : ℕ) : Prop :=
  ∃ a b : Fin k → V, ∀ i j, i < j → G.Adj (a i) (b j) ∧ ¬ G.Adj (a j) (b i)

/-- The defining property of `SimpleGraph.HasOrderProperty`. -/
theorem hasOrderProperty_iff : G.HasOrderProperty k ↔
    ∃ a b : Fin k → V, ∀ i j, i < j → G.Adj (a i) (b j) ∧ ¬ G.Adj (a j) (b i) :=
  Iff.rfl

/-- Every graph has the `0`-order property, with the empty families of vertices. -/
@[simp]
theorem hasOrderProperty_zero : G.HasOrderProperty 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0⟩

variable {G}

/-- The order property is antitone in `k`. -/
theorem HasOrderProperty.mono (h : G.HasOrderProperty l) (hkl : k ≤ l) : G.HasOrderProperty k := by
  -- Restrict the witnesses along `Fin.castLE`, which is strictly monotone.
  obtain ⟨a, b, hab⟩ := h
  exact ⟨fun i ↦ a (Fin.castLE hkl i), fun j ↦ b (Fin.castLE hkl j),
    fun i j hij ↦ hab _ _ ((Fin.castLE_lt_castLE_iff hkl).2 hij)⟩

/-- If the pullback of `G'` along any map `f` has the `k`-order property, then so has `G'`. -/
theorem HasOrderProperty.of_comap {f : V → W} (h : (G'.comap f).HasOrderProperty k) :
    G'.HasOrderProperty k := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨fun i ↦ f (a i), fun j ↦ f (b j), fun i j hij ↦ by
    simpa only [comap_adj] using hab i j hij⟩

/-- The order property passes along a graph embedding. -/
theorem HasOrderProperty.map (f : G ↪g G') (h : G.HasOrderProperty k) :
    G'.HasOrderProperty k :=
  .of_comap (f := f) (by rwa [show G'.comap f = G by ext; simp])

/-- If an induced subgraph has the `k`-order property, then so has the graph. -/
theorem HasOrderProperty.of_induce {s : Set V} (h : (G.induce s).HasOrderProperty k) :
    G.HasOrderProperty k :=
  .of_comap h

/-! ### The half-graph -/

/-- The half-graph of size `k` on `Fin k ⊕ Fin k`: `inl i ~ inr j` exactly when `i < j`, and no
two vertices on the same side are adjacent. -/
def halfGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | .inl i, .inr j => i < j
    | .inr j, .inl i => i < j
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

/-- Across the two sides of the half-graph, `inl i ~ inr j` exactly when `i < j`. -/
@[simp]
theorem halfGraph_adj_inl_inr {i j : Fin k} : (halfGraph k).Adj (.inl i) (.inr j) ↔ i < j :=
  -- This and the next three lemmas unfold the `Adj` field of `halfGraph`, a `match` on the sides.
  Iff.rfl

/-- Across the two sides of the half-graph, `inr j ~ inl i` exactly when `i < j`. -/
@[simp]
theorem halfGraph_adj_inr_inl {i j : Fin k} : (halfGraph k).Adj (.inr j) (.inl i) ↔ i < j :=
  Iff.rfl

/-- No two vertices `inl i` and `inl j` of the half-graph are adjacent. -/
@[simp]
theorem not_halfGraph_adj_inl_inl {i j : Fin k} : ¬ (halfGraph k).Adj (.inl i) (.inl j) :=
  id

/-- No two vertices `inr i` and `inr j` of the half-graph are adjacent. -/
@[simp]
theorem not_halfGraph_adj_inr_inr {i j : Fin k} : ¬ (halfGraph k).Adj (.inr i) (.inr j) :=
  id

/-- Adjacency in the half-graph is decided by the order of `Fin k`. -/
instance (k : ℕ) : DecidableRel (halfGraph k).Adj
  | .inl i, .inr j => decidable_of_iff (i < j) halfGraph_adj_inl_inr.symm
  | .inr j, .inl i => decidable_of_iff (i < j) halfGraph_adj_inr_inl.symm
  | .inl _, .inl _ => .isFalse not_halfGraph_adj_inl_inl
  | .inr _, .inr _ => .isFalse not_halfGraph_adj_inr_inr

/-- The half-graph of size `k` has the `k`-order property, with `a i = inl i` and
`b j = inr j`. -/
theorem hasOrderProperty_halfGraph (k : ℕ) : (halfGraph k).HasOrderProperty k :=
  ⟨Sum.inl, Sum.inr, fun _ _ hij ↦
    ⟨halfGraph_adj_inl_inr.2 hij, fun h ↦ lt_asymm hij (halfGraph_adj_inl_inr.1 h)⟩⟩

/-! ### Neighbourhood traces -/

variable (G) [DecidableRel G.Adj]

open scoped Classical in
/-- The neighbourhood traces on a finite set `A`: the subsets of `A` of the form
`{a ∈ A | G.Adj b a}` for a vertex `b` of the whole graph. The family is finite for every vertex
type. -/
noncomputable def neighborTraces (A : Finset V) : Finset (Finset V) :=
  A.powerset.filter fun T ↦ ∃ b, A.filter (G.Adj b ·) = T

variable {G}

/-- A finite set `T` is a neighbourhood trace on `A` exactly when `T = {a ∈ A | G.Adj b a}` for
some vertex `b`. -/
@[simp]
theorem mem_neighborTraces {A T : Finset V} :
    T ∈ G.neighborTraces A ↔ ∃ b, A.filter (G.Adj b ·) = T := by
  classical
  simp only [neighborTraces, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨b, rfl⟩
  exact filter_subset _ _

/-- Each neighbourhood trace on `A` is a subset of `A`. -/
theorem subset_of_mem_neighborTraces {A T : Finset V} (hT : T ∈ G.neighborTraces A) : T ⊆ A := by
  obtain ⟨b, rfl⟩ := mem_neighborTraces.1 hT
  exact filter_subset _ _

/-- A set `s` shattered by the neighbourhood traces on a finite set gives the `#s`-order
property. -/
theorem HasOrderProperty.of_shatters [DecidableEq V] {A s : Finset V}
    (hs : (G.neighborTraces A).Shatters s) :
    G.HasOrderProperty #s := by
  -- Enumerate `s` as `a 0, ..., a (#s - 1)` and take for `b j` a vertex whose trace on `s` is
  -- `{a i | i < j}`.
  have hsA : s ⊆ A := by
    obtain ⟨T, hT, hsT⟩ := hs.exists_superset
    exact hsT.trans (subset_of_mem_neighborTraces hT)
  set a : Fin #s → V := fun i ↦ s.equivFin.symm i
  have ha_inj : Function.Injective a := Subtype.val_injective.comp s.equivFin.symm.injective
  have has : ∀ i, a i ∈ s := fun i ↦ (s.equivFin.symm i).property
  have hb : ∀ j : Fin #s, ∃ b, ∀ i, G.Adj b (a i) ↔ i < j := by
    intro j
    obtain ⟨T, hT, hsT⟩ := @hs ((univ.filter (· < j)).image a)
      (image_subset_iff.2 fun i _ ↦ has i)
    obtain ⟨b, rfl⟩ := mem_neighborTraces.1 hT
    refine ⟨b, fun i ↦ ?_⟩
    have := congrArg (a i ∈ ·) hsT
    simpa [has i, hsA (has i), ha_inj.mem_finset_image] using this
  choose b hb using hb
  exact ⟨a, b, fun i j hij ↦ ⟨((hb j i).2 hij).symm,
    fun h ↦ lt_asymm hij ((hb i j).1 h.symm)⟩⟩

/-- Without the `k`-order property, the neighbourhood traces on a finite set have VC dimension
less than `k`. -/
theorem vcDim_neighborTraces_lt [DecidableEq V] (h : ¬ G.HasOrderProperty k) (A : Finset V) :
    (G.neighborTraces A).vcDim < k := by
  obtain _ | k := k
  · exact absurd (hasOrderProperty_zero G) h
  · refine Nat.lt_succ_of_le (vcDim_le_iff.2 fun s hs ↦ ?_)
    by_contra! hks
    exact h ((HasOrderProperty.of_shatters hs).mono hks)

/-- **Malliaris-Shelah, Claim 2.6.** Without the `k`-order property, a finite set `A` has at most
`∑ i < k, (#A).choose i` neighbourhood traces. The vertices that realize the traces range over the
whole vertex type, which need not be finite. -/
theorem card_neighborTraces_le (h : ¬ G.HasOrderProperty k) (A : Finset V) :
    #(G.neighborTraces A) ≤ ∑ i ∈ range k, (#A).choose i := by
  classical
  refine (card_le_card_shatterer _).trans
    ((card_shatterer_le_sum_vcDim_of_forall_subset fun _ ↦ subset_of_mem_neighborTraces).trans
      (sum_le_sum_of_subset fun i hi ↦ ?_))
  exact mem_range.2 ((mem_Iic.1 hi).trans_lt (vcDim_neighborTraces_lt h A))

end SimpleGraph
