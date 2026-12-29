/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import TauCeti.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Recognizing connectedness from vertex deletions

A finite graph on at least three vertices is connected exactly when two distinct vertex
deletions leave connected graphs. Thus connectedness can be read from the isomorphism classes
of the vertex-deleted graphs.

The forward implication uses two leaves of a spanning tree. For the reverse implication,
the two connected induced graphs cover the vertex set and have a common vertex.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- A finite graph on at least three vertices is connected exactly when deleting either of
two distinct vertices leaves a connected graph. The cardinality bound also implies finiteness,
so no separate finiteness instance is required. -/
theorem connected_iff_exists_pair_connected_induce_compl_singleton (G : SimpleGraph V)
    (hcard : 3 ≤ Nat.card V) :
    G.Connected ↔ ∃ u v : V, u ≠ v ∧ (G.induce ({u}ᶜ : Set V)).Connected ∧
      (G.induce ({v}ᶜ : Set V)).Connected := by
  have := Nat.finite_of_card_ne_zero (by omega : Nat.card V ≠ 0)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  classical
  constructor
  · intro hG
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    let := Fintype.ofFinite V
    obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
    exact ⟨u, v, huv,
      (hT.connected.induce_compl_singleton_of_degree_eq_one hu).mono (comap_monotone _ hTG),
      (hT.connected.induce_compl_singleton_of_degree_eq_one hv).mono (comap_monotone _ hTG)⟩
  · rintro ⟨u, v, huv, hu, hv⟩
    have hcard' : 3 ≤ ENat.card V := by simpa [ENat.card_eq_coe_natCard] using hcard
    obtain ⟨w, hwu, hwv⟩ := ENat.exists_ne_ne_of_three_le hcard' u v
    have hconn := G.induce_union_connected hu.preconnected hv.preconnected ⟨w, hwu, hwv⟩
    have hunion : ({u}ᶜ ∪ {v}ᶜ : Set V) = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      grind
    rw [hunion] at hconn
    exact G.induceUnivIso.connected_iff.mp hconn

namespace Walk

variable {G : SimpleGraph V} {X Y : Set V} {u v : V}

/-- Deleting one or both ends of a path of length at least two from a preconnected set
preserves preconnectedness if every remaining vertex off the path adjacent to either end
has a neighbour on the remaining path. -/
theorem IsPath.preconnected_induce_of_boundary {q : G.Walk u v}
    (hq : q.IsPath) (hl : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X)
    (hX : (G.induce X).Preconnected) (hYX : Y ⊆ X) (hd : X \ {u, v} ⊆ Y)
    (hb : ∀ x ∈ Y, x ∉ q.support → (G.Adj u x ∨ G.Adj v x) →
      ∃ w ∈ q.support, w ∈ Y ∧ G.Adj w x) : (G.induce Y).Preconnected := by
  obtain ⟨r, _, _, hr⟩ := hq.exists_isSubwalk_interior hl
  have hsub : q.interior ⊆ Y := by
    intro w hw
    obtain ⟨hm, hu, hv⟩ := mem_interior.mp hw
    exact hd ⟨hs w hm, by simp [hu, hv]⟩
  have hc : (G.induce q.interior).Connected := hr.symm ▸ r.connected_induce_support
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  let R (w : V) (hw : w ∈ Y) := (G.induce Y).Reachable ⟨a, hsub ha⟩ ⟨w, hw⟩
  have hA {w : V} (hw : w ∈ q.interior) : R w (hsub hw) :=
    (hc.preconnected ⟨a, ha⟩ ⟨w, hw⟩).map (induceHomOfLE _ hsub).toHom
  have step {x y : V} {hx : x ∈ Y} (hr : R x hx) (hxy : G.Adj x y) (hy : y ∈ Y) :
      R y hy := hr.trans (induce_adj.mpr hxy).reachable
  have hpath {w : V} (hw : w ∈ q.support) (hy : w ∈ Y) : R w hy := by
    have hnil : ¬q.Nil := not_nil_iff_lt_length.mpr (by omega)
    rcases mem_support_iff_eq_or_mem_interior.mp hw with rfl | rfl | hi
    · exact step (hA (hr.symm ▸ r.start_mem_support)) (q.adj_snd hnil).symm hy
    · exact step (hA (hr.symm ▸ r.end_mem_support)) (q.adj_penultimate hnil) hy
    · exact hA hi
  suffices (G.induce Y).Connected from this.preconnected
  refine ((G.induce Y).connected_iff_exists_forall_reachable).mpr ⟨⟨a, hsub ha⟩,
    fun z ↦ ?_⟩
  have hz := hX ⟨a, hYX (hsub ha)⟩ ⟨z, hYX z.property⟩
  refine hz.imp_of_adj (p := fun (x : X) ↦ ∀ hx : x.val ∈ Y, R x hx) ?_ (fun _ ↦ .rfl) z.property
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy hr hyY
  have h := induce_adj.mp hxy
  by_cases hxY : x ∈ Y
  · exact step (hr hxY) h hyY
  by_cases hm : y ∈ q.support
  · exact hpath hm hyY
  have he : x ∈ ({u, v} : Set V) := by by_contra hn; exact hxY (hd ⟨hx, hn⟩)
  have e : G.Adj u y ∨ G.Adj v y := by
    change G.Adj x y at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    exact he.elim (fun eq ↦ .inl (eq ▸ h)) (fun eq ↦ .inr (eq ▸ h))
  obtain ⟨w, hw, hwY, hw'⟩ := hb y hyY hm e
  exact step (hpath hw hwY) hw' hyY

end Walk

end SimpleGraph
