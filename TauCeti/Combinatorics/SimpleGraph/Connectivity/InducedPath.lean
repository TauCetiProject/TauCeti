/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Walk.InducedPath
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Connectivity and longest induced paths

A finite part of a connected vertex set lies in a finite connected part.
Inside such a finite set we can choose a longest induced path. Deleting either
end preserves connectivity. For simultaneous deletion the only possible
obstruction comes from common neighbours of the ends avoiding the interior.
These deletions are used in the induction of the Roussel–Rubio lemma.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {u v : V}

/-- A finite subset of a preconnected vertex set can be enlarged inside it
to a finite preconnected set. -/
theorem Preconnected.exists_finite_induce_preconnected (hX : (G.induce X).Preconnected)
    (hY : Y.Finite) (hYX : Y ⊆ X) :
    ∃ Z, Y ⊆ Z ∧ Z ⊆ X ∧ Z.Finite ∧ (G.induce Z).Preconnected := by
  induction Y, hY using Set.Finite.induction_on with
  | empty => exact ⟨∅, by simp, by simp, Set.finite_empty, .of_subsingleton⟩
  | @insert a Y _ _ ih =>
    obtain ⟨ha, hYX⟩ := Set.insert_subset_iff.mp hYX
    rcases Y.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact ⟨{a}, by simp, by simpa, Set.finite_singleton _, .of_subsingleton⟩
    obtain ⟨Z, hYZ, hZX, hf, hc⟩ := ih hYX
    obtain ⟨p⟩ := hX ⟨a, ha⟩ ⟨b, hYX hb⟩
    let q : G.Walk a b := p.map (Embedding.induce X).toHom
    refine ⟨Z ∪ {w | w ∈ q.support}, Set.insert_subset (.inr q.start_mem_support)
      (hYZ.trans Set.subset_union_left), Set.union_subset hZX ?_, hf.union q.support.finite_toSet,
      (induce_union_connected hc q.connected_induce_support.preconnected
        ⟨b, hYZ hb, q.end_mem_support⟩).preconnected⟩
    exact fun w hw ↦ p.forall_mem_support_map_induce w hw

/-- Two distinct nonadjacent vertices in a finite preconnected set ensure
that a longest induced path in the set has length at least two. -/
theorem Preconnected.exists_longest_isInducedPath (hX : (G.induce X).Preconnected)
    (hf : X.Finite) (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) (hn : ¬G.Adj u v) :
    ∃ (a b : V) (q : G.Walk a b), q.IsInducedPath ∧ 2 ≤ q.length ∧
      (∀ w ∈ q.support, w ∈ X) ∧
      ∀ {s t : V} (r : G.Walk s t), r.IsInducedPath → (∀ w ∈ r.support, w ∈ X) →
        r.length ≤ q.length := by
  let L := {n | ∃ (a b : V) (q : G.Walk a b), q.IsInducedPath ∧
    (∀ w ∈ q.support, w ∈ X) ∧ q.length = n}
  have hb : L ⊆ Set.Iic X.ncard := by
    rintro _ ⟨a, b, q, hq, hs, rfl⟩
    have h := List.Nodup.length_le_ncard hq.isPath.support_nodup hf hs
    rw [Walk.length_support] at h
    exact (Nat.le_succ _).trans h
  obtain ⟨r⟩ := hX ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨p, hp, hc, hs⟩ := Walk.exists_isPath_isChordless_of_forall_mem_support _
    r.forall_mem_support_map_induce
  have hi : p.IsInducedPath := ⟨hp, hc⟩
  have hm : p.length ∈ L := ⟨u, v, p, hi, hs, rfl⟩
  have hbd : BddAbove L := ⟨_, hb⟩
  obtain ⟨a, b, q, hq, hsub, he⟩ := Nat.sSup_mem (s := L) ⟨_, hm⟩ hbd
  have hmax : ∀ {n}, n ∈ L → n ≤ q.length := fun h ↦ (le_csSup hbd h).trans_eq he.symm
  refine ⟨a, b, q, hq, ?_, hsub, fun r hr hs ↦ hmax ⟨_, _, r, hr, hs, rfl⟩⟩
  have h₀ := Walk.not_nil_iff_lt_length.mp (hp.nil_iff_eq.not.mpr hne)
  have h₁ := hi.adj_iff_length_eq_one.not.mp hn
  have := hmax hm
  omega

namespace Walk

private theorem preconnected_of_boundary {q : G.Walk u v}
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
  -- Start with the component containing the interior and any surviving ends.
  let A := Subtype.val '' ((G.induce Y).connectedComponentMk ⟨a, hsub ha⟩).supp
  have hA : q.interior ⊆ A := fun w hw ↦ ConnectedComponent.mem_image_val_supp_iff.mpr
    ⟨hsub hw, ConnectedComponent.eq.mpr ((hc.preconnected ⟨w, hw⟩ ⟨a, ha⟩).map
      (induceHomOfLE _ hsub).toHom)⟩
  have step {x y : V} (hx : x ∈ A) (hxy : G.Adj x y) (hy : y ∈ Y) : y ∈ A :=
    ConnectedComponent.mem_image_val_supp_of_adj hx hxy hy
  have hpath {w : V} (hw : w ∈ q.support) (hy : w ∈ Y) : w ∈ A := by
    have hnil : ¬q.Nil := not_nil_iff_lt_length.mpr (by omega)
    rcases mem_support_iff_eq_or_mem_interior.mp hw with rfl | rfl | hi
    · exact step (hA (hr.symm ▸ r.start_mem_support)) (q.adj_snd hnil).symm hy
    · exact step (hA (hr.symm ▸ r.end_mem_support)) (q.adj_penultimate hnil) hy
    · exact hA hi
  suffices hall : Y ⊆ A by
    have H (x : Y) := (ConnectedComponent.mem_image_val_supp_iff.mp (hall x.property)).choose_spec
    exact fun x y ↦ ConnectedComponent.eq.mp ((H x).trans (H y).symm)
  -- A different component must have an edge to a deleted end.
  intro z hz
  by_contra hn
  obtain ⟨⟨x, hx⟩, ⟨hxY, hxA⟩, ⟨y, hy⟩, hyo, hxy⟩ := hX.exists_adj_of_mem_of_notMem
    (s := Subtype.val ⁻¹' (Y \ A)) (a := ⟨z, hYX hz⟩) (b := ⟨a, hs a (mem_interior.mp ha).1⟩)
    ⟨hz, hn⟩ (fun h ↦ h.2 (hA ha))
  have hyY : y ∉ Y := fun h ↦ hyo ⟨h, fun h' ↦ hxA (step h' (induce_adj.mp hxy).symm hxY)⟩
  have hxm : x ∉ q.support := fun h ↦ hxA (hpath h hxY)
  have e : G.Adj u x ∨ G.Adj v x := by
    have : y ∈ ({u, v} : Set V) := by by_contra h; exact hyY (hd ⟨hy, h⟩)
    rcases this with rfl | h
    · exact .inl (induce_adj.mp hxy).symm
    · rw [Set.mem_singleton_iff] at h
      exact .inr (h ▸ (induce_adj.mp hxy).symm)
  obtain ⟨w, hw, hY, h⟩ := hb x hxY hxm e
  exact hxA (step (hpath hw hY) h hxY)

/-- Deleting either or both ends of a longest induced path preserves
preconnectedness provided that, when deleting both, every common neighbour
off the path sees an interior vertex. -/
theorem IsInducedPath.preconnected_induce_of_longest {q : G.Walk u v}
    (hq : q.IsInducedPath) (hl : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X)
    (hmax : ∀ {s t : V} (r : G.Walk s t), r.IsInducedPath → (∀ w ∈ r.support, w ∈ X) →
      r.length ≤ q.length)
    (hX : (G.induce X).Preconnected) (hYX : Y ⊆ X) (hd : X \ {u, v} ⊆ Y)
    (hboth : u ∉ Y → v ∉ Y → ∀ z ∈ X, z ∉ q.support → G.Adj u z → G.Adj v z →
      ∃ w ∈ q.interior, G.Adj w z) : (G.induce Y).Preconnected := by
  apply preconnected_of_boundary hq.isPath hl hs hX hYX hd
  intro x hxY hxm e
  by_contra! hn
  have hno (w) (hw : w ∈ q.interior) : ¬G.Adj w x := by
    obtain ⟨hm, hu, hv⟩ := mem_interior.mp hw
    exact hn w hm (hd ⟨hs w hm, by simp [hu, hv]⟩)
  have hx := hYX hxY
  have ext {a b : V} {p : G.Walk a b} (hp : p.IsInducedPath) (hm : p.support.Perm q.support)
      (hi : p.interior = q.interior) (he : p.length = q.length) (h : G.Adj b x) : G.Adj a x := by
    by_contra hax
    have hp' := hp.concat h (fun h ↦ hxm (hm.mem_iff.mp h)) fun w hw hwb hwx ↦
      hno w (hi ▸ mem_interior.mpr ⟨hw, fun h ↦ hax (h ▸ hwx), hwb⟩) hwx
    have := hmax _ hp' (by simp [hm.mem_iff]; grind)
    simp [he] at this
  have hu := e.elim id (ext hq (.refl _) rfl rfl)
  have hv := e.elim (ext hq.reverse (by simp) (by simp) (by simp)) id
  obtain ⟨w, hw, h⟩ := hboth (fun h ↦ hn u q.start_mem_support h hu)
    (fun h ↦ hn v q.end_mem_support h hv) x hx hxm hu hv
  exact hno w hw h

end Walk

end SimpleGraph
