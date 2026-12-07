/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Data.Finset.Card
import TauCeti.Data.Set.PowersetCard

/-!
# Johnson graphs

The Johnson graph `TauCeti.johnsonGraph α k`, written `J(|α|, k)`, has the `k`-element subsets
of `α` as vertices, two of them adjacent when they are distinct and meet in `k - 1` points; it is
the graph of the Johnson association scheme at distance one. Its vertex type is that of the Kneser
graph `TauCeti.kneserGraph α k`. The triangular graph `T(m)` is `J(m, 2)`: two distinct
`2`-subsets are adjacent when they share a point.

## Main definitions

* `TauCeti.johnsonGraph α k`: the Johnson graph of the `k`-element subsets of `α`.
* `Equiv.johnsonGraphIso`: a bijection `e : α ≃ β` induces an isomorphism of `J(|α|, k)` with
  `J(|β|, k)`.

## Main results

* `TauCeti.johnsonGraph_adj`: adjacency in the Johnson graph.
* `TauCeti.johnsonGraph_adj_iff_exists`: the neighbours of `s` are the sets obtained from `s` by
  exchanging one element of `s` for one element outside `s`.
* `TauCeti.johnsonGraph_isRegularOfDegree`: for finite `α`, `J(|α|, k)` is regular of degree
  `k(|α| - k)`.
* `TauCeti.johnsonGraph_dist`: the distance of two `k`-subsets `s`, `t` is `k - |s ∩ t|`.
* `TauCeti.johnsonGraph_one_eq_kneserGraph`, `TauCeti.nonempty_iso_johnsonGraph_one`: `J(|α|, 1)`
  is `KG(α, 1)`, isomorphic to the complete graph on `α`.
* `TauCeti.kneserGraph_two_eq_compl`: `KG(α, 2)` is the complement of `J(|α|, 2)`.
* `TauCeti.isVertexTransitive_johnsonGraph`: `J(|α|, k)` is vertex-transitive, already under the
  automorphisms `Equiv.johnsonGraphIso` induced by the permutations of `α`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 12.4.2, p. 179.

The regularity and the complement of `J(|α|, 2)` follow B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file `ASGT/GraphSpectra/Families.lean`
(`johnsonGraph_isRegularOfDegree`, `kneserGraph_two_eq_compl`), adapted with AI assistance.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α] {k : ℕ}

variable (α k) in
/-- The Johnson graph `J(|α|, k)`: the `k`-element subsets of `α`, two of them adjacent when they
are distinct and meet in `k - 1` points. -/
def johnsonGraph : SimpleGraph {s : Finset α | s.card = k} where
  Adj s t := s ≠ t ∧ #((s : Finset α) ∩ t) + 1 = k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two `k`-subsets are adjacent in `J(|α|, k)` when they are distinct and meet in `k - 1`
points. -/
@[simp, grind =]
theorem johnsonGraph_adj {s t : {s : Finset α | s.card = k}} :
    (johnsonGraph α k).Adj s t ↔ s ≠ t ∧ #((s : Finset α) ∩ t) + 1 = k :=
  Iff.rfl

/-- Adjacency in the Johnson graph is decidable when equality on `α` is. -/
instance (k : ℕ) : DecidableRel (johnsonGraph α k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ johnsonGraph_adj

/-- **The exchange form of adjacency.** Two `k`-subsets `s` and `t` are adjacent in `J(|α|, k)`
exactly when `t` is obtained from `s` by exchanging one element `a ∈ s` for one element `b ∉ s`. -/
theorem johnsonGraph_adj_iff_exists {s t : {s : Finset α | s.card = k}} :
    (johnsonGraph α k).Adj s t ↔
      ∃ a ∈ (s : Finset α), ∃ b ∉ (s : Finset α),
        (t : Finset α) = insert b ((s : Finset α).erase a) := by
  have hs : #(s : Finset α) = k := s.property
  have ht : #(t : Finset α) = k := t.property
  rw [johnsonGraph_adj]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨a, ha⟩ := card_eq_one.1 (by
      rw [card_sdiff, inter_comm]; omega : #((s : Finset α) \ t) = 1)
    obtain ⟨b, hb⟩ := card_eq_one.1 (by rw [card_sdiff]; omega : #((t : Finset α) \ s) = 1)
    have ha' := mem_sdiff.1 (ha ▸ mem_singleton_self a)
    have hb' := mem_sdiff.1 (hb ▸ mem_singleton_self b)
    refine ⟨a, ha'.1, b, hb'.2, ext fun x ↦ ?_⟩
    have hxa : x ∈ (s : Finset α) \ t ↔ x = a := by rw [ha, mem_singleton]
    have hxb : x ∈ (t : Finset α) \ s ↔ x = b := by rw [hb, mem_singleton]
    simp only [mem_sdiff] at hxa hxb
    simp only [mem_insert, mem_erase]
    grind
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨fun hst ↦ hb (hst ▸ h ▸ mem_insert_self b _), ?_⟩
    rw [h, inter_insert_of_notMem hb, inter_eq_right.2 (erase_subset a _), card_erase_add_one ha,
      hs]

/-- The intersection with a fixed set grows by at most one along an edge of `J(|α|, k)`. -/
private theorem card_inter_le_of_adj {u v : {s : Finset α | s.card = k}}
    (h : (johnsonGraph α k).Adj u v) (t : Finset α) :
    #((v : Finset α) ∩ t) ≤ #((u : Finset α) ∩ t) + 1 := by
  obtain ⟨a, -, b, -, hv⟩ := johnsonGraph_adj_iff_exists.1 h
  refine (card_le_card fun x hx ↦ ?_).trans (card_insert_le b ((u : Finset α) ∩ t))
  rw [hv] at hx
  simp only [mem_inter, mem_insert, mem_erase] at hx ⊢
  tauto

/-- Along a walk of length `ℓ` from `u` to `t` in `J(|α|, k)`, `k ≤ |u ∩ t| + ℓ`. -/
private theorem le_card_inter_add_length {u t : {s : Finset α | s.card = k}}
    (p : (johnsonGraph α k).Walk u t) : k ≤ #((u : Finset α) ∩ t) + p.length := by
  induction p with
  | @nil u =>
    have hu : #(u : Finset α) = k := u.property
    rw [inter_self, SimpleGraph.Walk.length_nil, hu, add_zero]
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := card_inter_le_of_adj h (w : Finset α)
    omega

/-- In `J(|α|, k)` there is a walk of length `k - |s ∩ t|` from `s` to `t`, exchanging one
element of `s \ t` for one of `t \ s` at each step. -/
private theorem exists_walk_length_eq (t : {s : Finset α | s.card = k}) :
    ∀ (n : ℕ) (s : {s : Finset α | s.card = k}), k - #((s : Finset α) ∩ t) = n →
      ∃ p : (johnsonGraph α k).Walk s t, p.length = n := by
  have ht : #(t : Finset α) = k := t.property
  intro n
  induction n with
  | zero =>
    intro s hn
    -- `Set.powersetCard α k` is by definition the vertex type `{s : Finset α | s.card = k}`.
    obtain rfl : s = t := by
      by_contra hst
      have := Set.powersetCard.card_inter_lt_of_ne hst
      omega
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro s hn
    have hs : #(s : Finset α) = k := s.property
    obtain ⟨a, ha⟩ : ((s : Finset α) \ t).Nonempty := by
      rw [← card_pos, card_sdiff, inter_comm]; omega
    obtain ⟨b, hb⟩ : ((t : Finset α) \ s).Nonempty := by
      rw [← card_pos, card_sdiff]; omega
    rw [mem_sdiff] at ha hb
    let s' : {s : Finset α | s.card = k} := ⟨insert b ((s : Finset α).erase a),
      (card_insert_erase ha.1 hb.2).trans hs⟩
    have hadj : (johnsonGraph α k).Adj s s' := johnsonGraph_adj_iff_exists.2 ⟨a, ha.1, b, hb.2, rfl⟩
    have hcard : #((s' : Finset α) ∩ t) = #((s : Finset α) ∩ t) + 1 := by
      rw [insert_inter_of_mem hb.1, erase_inter, erase_eq_of_notMem fun h ↦ ha.2 (mem_inter.1 h).2,
        card_insert_of_notMem fun h ↦ hb.2 (mem_inter.1 h).1]
    obtain ⟨p, hp⟩ := ih s' (by omega)
    exact ⟨SimpleGraph.Walk.cons hadj p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

/-- **Distance in the Johnson graph.** Two `k`-subsets `s` and `t` are at distance `k - |s ∩ t|`
in `J(|α|, k)`: one step exchanges one element of `s \ t` for one of `t \ s`, and each step
changes `|s ∩ t|` by at most one. -/
theorem johnsonGraph_dist (s t : {s : Finset α | s.card = k}) :
    (johnsonGraph α k).dist s t = k - #((s : Finset α) ∩ t) := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq t _ s rfl
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := (p.reachable).exists_walk_length_eq_dist
  have := le_card_inter_add_length q
  omega

variable (α k) in
/-- **Degree in the Johnson graph.** `J(n, k)` is regular of degree `k(n - k)`: a neighbour of
`s` is chosen by the element of `s` to drop and the element of its complement to add. -/
theorem johnsonGraph_isRegularOfDegree [Fintype α] :
    (johnsonGraph α k).IsRegularOfDegree (k * (Fintype.card α - k)) := by
  intro s
  have hs : #(s : Finset α) = k := s.property
  have hcard : #((s : Finset α) ×ˢ (s : Finset α)ᶜ) = k * (Fintype.card α - k) := by
    rw [card_product, card_compl, hs]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard]
  symm
  refine card_bij (fun p hp ↦ ⟨insert p.2 ((s : Finset α).erase p.1),
      (card_insert_erase (mem_product.1 hp).1 (mem_compl.1 (mem_product.1 hp).2)).trans hs⟩)
    (fun p hp ↦ ?_) (fun p hp q hq h ↦ ?_) (fun t ht ↦ ?_)
  · rw [mem_product, mem_compl] at hp
    exact (SimpleGraph.mem_neighborFinset _ _ _).2
      (johnsonGraph_adj_iff_exists.2 ⟨_, hp.1, _, hp.2, rfl⟩)
  · rw [mem_product, mem_compl] at hp hq
    have h' : insert p.2 ((s : Finset α).erase p.1) = insert q.2 ((s : Finset α).erase q.1) :=
      congrArg Subtype.val h
    have hb : p.2 = q.2 := by
      have := h' ▸ mem_insert_self p.2 _
      grind
    have ha : p.1 = q.1 := by
      by_contra hne
      have := h' ▸ (mem_insert_of_mem (mem_erase.2 ⟨fun h ↦ hne h.symm, hq.1⟩) :
        q.1 ∈ insert p.2 ((s : Finset α).erase p.1))
      grind
    exact Prod.ext ha hb
  · obtain ⟨a, ha, b, hb, h⟩ :=
      johnsonGraph_adj_iff_exists.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 ht)
    exact ⟨(a, b), mem_product.2 ⟨ha, mem_compl.2 hb⟩, Subtype.ext h.symm⟩

variable (α) in
/-- `J(|α|, 1)` is the Kneser graph `KG(α, 1)`: two distinct singletons are disjoint. -/
theorem johnsonGraph_one_eq_kneserGraph : johnsonGraph α 1 = kneserGraph α 1 := by
  ext s t
  rw [johnsonGraph_adj, kneserGraph_adj, disjoint_iff_inter_eq_empty, ← card_eq_zero,
    Nat.add_eq_right]

variable (α) in
/-- `J(|α|, 1)` is isomorphic to the complete graph on `α`. -/
theorem nonempty_iso_johnsonGraph_one : Nonempty (johnsonGraph α 1 ≃g (⊤ : SimpleGraph α)) := by
  rw [johnsonGraph_one_eq_kneserGraph]
  exact ⟨kneserGraphOneIso α⟩

variable (α) in
/-- The Kneser graph `KG(α, 2)` is the complement of the triangular graph `J(|α|, 2)`: two
distinct `2`-subsets either meet in one point or are disjoint. -/
theorem kneserGraph_two_eq_compl : kneserGraph α 2 = (johnsonGraph α 2)ᶜ := by
  ext s t
  -- `Set.powersetCard α 2` is by definition the vertex type `{s : Finset α | s.card = 2}`.
  have hne : s ≠ t → #((s : Finset α) ∩ t) < 2 := Set.powersetCard.card_inter_lt_of_ne
  rw [kneserGraph_adj, SimpleGraph.compl_adj, johnsonGraph_adj, disjoint_iff_inter_eq_empty,
    ← card_eq_zero]
  grind

end TauCeti

namespace Equiv

open TauCeti

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- A bijection `e : α ≃ β` induces an isomorphism of `J(|α|, k)` with `J(|β|, k)`, given by
`s ↦ s.map e`. -/
def johnsonGraphIso (e : α ≃ β) (k : ℕ) : johnsonGraph α k ≃g johnsonGraph β k where
  toEquiv := e.finsetCongr.subtypeEquiv fun s => by simp
  map_rel_iff' {s t} := by simp [Subtype.ext_iff, ← map_inter]

/-- The isomorphism `e.johnsonGraphIso k` sends `s` to `s.map e`. -/
@[simp]
theorem val_johnsonGraphIso_apply (e : α ≃ β) (k : ℕ) (s : {s : Finset α | s.card = k}) :
    (e.johnsonGraphIso k s : Finset β) = (s : Finset α).map e.toEmbedding :=
  (rfl)

/-- The identity of `α` induces the identity of `J(|α|, k)`. -/
@[simp]
theorem johnsonGraphIso_refl (k : ℕ) : (Equiv.refl α).johnsonGraphIso k = SimpleGraph.Iso.refl := by
  ext s : 2
  simp

/-- The isomorphism induced by a composite of bijections is the composite of the induced
isomorphisms. -/
@[simp]
theorem johnsonGraphIso_trans (e : α ≃ β) (f : β ≃ γ) (k : ℕ) :
    (e.trans f).johnsonGraphIso k = (e.johnsonGraphIso k).trans (f.johnsonGraphIso k) := by
  ext s : 2
  simp [Finset.map_map]

/-- The inverse of the isomorphism induced by `e` is induced by `e.symm`. -/
@[simp]
theorem johnsonGraphIso_symm (e : α ≃ β) (k : ℕ) :
    (e.johnsonGraphIso k).symm = e.symm.johnsonGraphIso k := by
  ext s : 1
  rw [RelIso.symm_apply_eq]
  ext : 1
  simp [Finset.map_map]

end Equiv

namespace TauCeti

variable {α : Type*} [DecidableEq α] {k : ℕ}

variable (α k) in
/-- **Johnson graphs are vertex-transitive.** For every ground type `α` and every `k`, the
automorphisms of `J(|α|, k)` induced by the permutations of `α` act transitively on its
vertices. -/
theorem isVertexTransitive_johnsonGraph : (johnsonGraph α k).IsVertexTransitive :=
  SimpleGraph.isVertexTransitive_iff.2 fun s t =>
    let ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (s : Finset α) t
      (s.property.trans t.property.symm)
    ⟨σ.johnsonGraphIso k, Subtype.ext hσ⟩

end TauCeti
