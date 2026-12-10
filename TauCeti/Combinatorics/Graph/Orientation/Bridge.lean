/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Harmonic

/-!
# Harmonic cochains carry no current through bridges

Fix a multigraph `G` with finitely many actual edges, chosen endpoint maps `tail` and `head`, and
rational edge lengths `ℓ`. For a set `S` of vertices, the edge pairing of a cochain `c` with the
differential of the indicator of `S` is the net current of `c` out of `S`: the sum of `c e / ℓ e`
over the edges leaving `S` minus the sum over the edges entering it. A harmonic cochain is
orthogonal to every exact cochain, so it satisfies Kirchhoff's current law for every cut: the
current leaving `S` equals the current entering it. In particular, if a single edge crosses
the cut, a harmonic cochain vanishes on it.

For an orientation of `G`, the edges crossing the cut of `S` in the sense of
`Graph.edgeCut` are exactly the edges with one chosen endpoint in `S`. A bridge is an edge forming
a cut by itself (`Graph.IsBridge`), so every harmonic cochain vanishes on every bridge. When no
length vanishes in the coefficient field the converse holds: an edge on which all harmonic
cochains vanish is a bridge, since the cochain supported on that edge is then exact and a potential
realizing it separates the two ends of the edge. Consequently the harmonic cochains are zero
exactly when `G` is a forest, and a cochain vanishing off the bridges is exact. For positive
lengths and coefficients of characteristic zero, the harmonic projection of a cochain vanishes on
the bridges and does not depend on the values of the cochain there.

When a tree is attached to a graph at one vertex, or a chain of edges is hung off it, every new
edge is a bridge of the enlarged graph. So these edges carry no harmonic current, and the
harmonic representative of a cohomology class does not see them. This is the form in which trees
of rational components in the dual graph of a semistable model drop out of harmonic
normalization.

## Main results

* `Graph.edgePairing_edgeDifferential_indicator`: the pairing with the differential of an
  indicator is the net current out of a set of vertices.
* `Graph.sum_div_out_eq_sum_div_in_of_mem_harmonicCochains`: Kirchhoff's current law for cuts.
* `Graph.apply_eq_zero_of_mem_harmonicCochains_of_crossing`: a harmonic cochain vanishes on an
  edge that is the only one crossing a cut.
* `Graph.Orientation.apply_eq_zero_of_mem_harmonicCochains_of_isBridge`: harmonic cochains
  vanish on bridges.
* `Graph.Orientation.isBridge_iff_forall_mem_harmonicCochains`: for nonzero lengths, an edge is a
  bridge exactly when every harmonic cochain vanishes on it.
* `Graph.Orientation.harmonicCochains_eq_bot_iff_isForest`: for nonzero lengths, the harmonic
  cochains are zero exactly on a forest.
* `Graph.Orientation.mem_exactCochains_of_forall_not_isBridge`: a cochain supported on bridges is
  exact.
* `Graph.Orientation.harmonicProjectionOnto_eq_of_forall_not_isBridge`: the harmonic projection
  only depends on the values off the bridges.

## References

* A. Besser and S. L. Zerbes, *Vologodsky integration on curves with semi-stable reduction*,
  arXiv:1711.06950, Corollary 1.2 and the subdivision argument preceding it.
* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957, Theorem 4.4.
-/

public section

open Finset

namespace Graph

variable {V E : Type*} {G : Graph V E}

/-! ### Currents through a cut -/

section Cut

variable (tail head : G.edgeSet → G.vertexSet) {k : Type*} [Field k] [Fintype G.edgeSet]
  (length : G.edgeSet → ℚ)

/-- The edge pairing of a cochain with the differential of the indicator of a set `S` of vertices
is the net current of the cochain out of `S`: the current on the edges with tail in `S` and head
outside, minus the current on the edges with head in `S` and tail outside. -/
theorem edgePairing_edgeDifferential_indicator (S : Set G.vertexSet) [DecidablePred (· ∈ S)]
    (c : G.edgeSet → k) :
    edgePairing length (edgeDifferential tail head (S.indicator 1)) c =
      ∑ e with tail e ∈ S ∧ head e ∉ S, c e / length e -
        ∑ e with head e ∈ S ∧ tail e ∉ S, c e / length e := by
  rw [edgePairing_apply, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh, neg_div]

variable {tail head length}

/-- *Kirchhoff's current law for cuts*: the current of a harmonic cochain out of any set of
vertices equals its current into that set. -/
theorem sum_div_out_eq_sum_div_in_of_mem_harmonicCochains {c : G.edgeSet → k}
    (hc : c ∈ harmonicCochains k tail head length) (S : Set G.vertexSet) [DecidablePred (· ∈ S)] :
    ∑ e with tail e ∈ S ∧ head e ∉ S, c e / length e =
      ∑ e with head e ∈ S ∧ tail e ∉ S, c e / length e := by
  rw [← orthogonal_exactCochains] at hc
  have h := hc _ (edgeDifferential_mem_exactCochains tail head (S.indicator 1))
  rwa [edgePairing_edgeDifferential_indicator, sub_eq_zero] at h

/-- A harmonic cochain vanishes on an edge that is the only edge crossing a cut, that is, the
only edge with exactly one endpoint in a given set of vertices. -/
theorem apply_eq_zero_of_mem_harmonicCochains_of_crossing {c : G.edgeSet → k}
    (hc : c ∈ harmonicCochains k tail head length) {e : G.edgeSet} (hlen : (length e : k) ≠ 0)
    (S : Set G.vertexSet) (hS : ∀ e', ¬(tail e' ∈ S ↔ head e' ∈ S) ↔ e' = e) : c e = 0 := by
  rw [← orthogonal_exactCochains] at hc
  have h := hc _ (edgeDifferential_mem_exactCochains tail head (S.indicator 1))
  rw [edgePairing_apply, sum_eq_single e (fun e' _ he' ↦ ?_) (by simp)] at h
  · have he := (hS e).2 rfl
    by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp_all
  · have he' : tail e' ∈ S ↔ head e' ∈ S := not_not.1 fun h ↦ he' ((hS e').1 h)
    by_cases ht : tail e' ∈ S
    · simp [ht, he'.1 ht]
    · simp [ht, mt he'.2 ht]

end Cut

/-! ### Bridges of an oriented graph -/

namespace Orientation

variable (o : G.Orientation)

/-- An actual edge crosses the cut of a set `S` exactly when one of its chosen endpoints lies in
`S` and the other does not. -/
theorem val_mem_edgeCut_iff (S : Set V) (e : G.edgeSet) :
    e.val ∈ G.edgeCut S ↔ ¬((o.tail e : V) ∈ S ↔ (o.head e : V) ∈ S) := by
  rw [(o.isLink e).mem_edgeCut_iff]
  tauto

variable {k : Type*} [Field k] [Fintype G.edgeSet] {length : G.edgeSet → ℚ}

/-- Every harmonic cochain vanishes on every bridge. -/
theorem apply_eq_zero_of_mem_harmonicCochains_of_isBridge {o : G.Orientation} {c : G.edgeSet → k}
    (hc : c ∈ harmonicCochains k o.tail o.head length) {e : G.edgeSet} (he : G.IsBridge e.val)
    (hlen : (length e : k) ≠ 0) : c e = 0 := by
  obtain ⟨S, -, hS⟩ := he.isEdgeCut_singleton.exists_edgeCut
  refine apply_eq_zero_of_mem_harmonicCochains_of_crossing hc hlen {v | v.val ∈ S}
    fun e' ↦ ?_
  have h := o.val_mem_edgeCut_iff S e'
  rw [hS, Set.mem_singleton_iff, Subtype.val_inj] at h
  exact h.symm

/-- On a forest every harmonic cochain is zero, provided no length vanishes in the coefficient
field. -/
theorem harmonicCochains_eq_bot_of_isForest (o : G.Orientation) (hG : G.IsForest)
    (hlen : ∀ e, (length e : k) ≠ 0) : harmonicCochains k o.tail o.head length = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun c hc ↦ funext fun e ↦ ?_
  exact apply_eq_zero_of_mem_harmonicCochains_of_isBridge hc (hG.isBridge e.property) (hlen e)

/-- If no length vanishes in the coefficient field and every harmonic cochain vanishes on an edge,
the edge is a bridge. -/
theorem isBridge_of_forall_mem_harmonicCochains (o : G.Orientation)
    (hlen : ∀ e, (length e : k) ≠ 0) {e : G.edgeSet}
    (h : ∀ c ∈ harmonicCochains k o.tail o.head length, c e = 0) : G.IsBridge e.val := by
  classical
  -- The cochain supported on `e` is orthogonal to the harmonic cochains, hence the differential
  -- of a potential `f`. The vertices where `f` takes its value at the tail of `e` form a set whose
  -- cut is `{e}`.
  have hδ : (Pi.single e 1 : G.edgeSet → k) ∈ exactCochains k o.tail o.head := by
    rw [← orthogonal_harmonicCochains o.tail o.head length hlen]
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun c hc ↦ ?_
    rw [edgePairing_apply, Fintype.sum_eq_single e fun e' he' ↦ by simp [he']]
    simp [h c hc]
  obtain ⟨f, hf⟩ := (mem_exactCochains_iff k _ _ _).1 hδ
  have hfe (e' : G.edgeSet) : f (o.tail e') - f (o.head e') = if e' = e then 1 else 0 := by
    rw [← edgeDifferential_apply, hf, Pi.single_apply]
  let S : Set V := {v | ∃ hv : v ∈ V(G), f ⟨v, hv⟩ = f (o.tail e)}
  have hmem (v : G.vertexSet) : (v : V) ∈ S ↔ f v = f (o.tail e) :=
    ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨v.property, hv⟩⟩
  refine isEdgeCut_iff.2 ⟨S, Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun x hx ↦ ?_⟩⟩
  · have he : f (o.tail e) - f (o.head e) = 1 := by simpa using hfe e
    rw [o.val_mem_edgeCut_iff, hmem, hmem]
    intro h
    replace h := h.1 rfl
    rw [h, sub_self] at he
    exact zero_ne_one he
  · have hxE : x ∈ E(G) := edgeCut_subset_edgeSet hx
    have hx' := (o.val_mem_edgeCut_iff S ⟨x, hxE⟩).1 hx
    rw [hmem, hmem] at hx'
    by_contra hne
    have hne' : (⟨x, hxE⟩ : G.edgeSet) ≠ e := fun h ↦ hne (congrArg Subtype.val h)
    have hx0 : f (o.tail ⟨x, hxE⟩) = f (o.head ⟨x, hxE⟩) := by
      simpa [hne', sub_eq_zero] using hfe ⟨x, hxE⟩
    exact hx' (by rw [hx0])

/-- When no length vanishes in the coefficient field, an edge is a bridge exactly when every
harmonic cochain vanishes on it. -/
theorem isBridge_iff_forall_mem_harmonicCochains (o : G.Orientation)
    (hlen : ∀ e, (length e : k) ≠ 0) (e : G.edgeSet) :
    G.IsBridge e.val ↔ ∀ c ∈ harmonicCochains k o.tail o.head length, c e = 0 :=
  ⟨fun he _ hc ↦ apply_eq_zero_of_mem_harmonicCochains_of_isBridge hc he (hlen e),
    isBridge_of_forall_mem_harmonicCochains o hlen⟩

/-- When no length vanishes in the coefficient field, the harmonic cochains are zero exactly when
the graph is a forest. -/
theorem harmonicCochains_eq_bot_iff_isForest (o : G.Orientation)
    (hlen : ∀ e, (length e : k) ≠ 0) :
    harmonicCochains k o.tail o.head length = ⊥ ↔ G.IsForest := by
  refine ⟨fun h ↦ isForest_iff_forall_isBridge.2 fun e he ↦ ?_,
    fun hG ↦ harmonicCochains_eq_bot_of_isForest o hG hlen⟩
  refine isBridge_of_forall_mem_harmonicCochains (e := ⟨e, he⟩) o hlen fun c hc ↦ ?_
  rw [h, Submodule.mem_bot] at hc
  simp [hc]

omit [Fintype G.edgeSet] in
/-- A cochain vanishing on every edge that is not a bridge is exact. -/
theorem mem_exactCochains_of_forall_not_isBridge [Finite G.edgeSet] (o : G.Orientation)
    {c : G.edgeSet → k} (hc : ∀ e : G.edgeSet, ¬G.IsBridge e.val → c e = 0) :
    c ∈ exactCochains k o.tail o.head := by
  have := Fintype.ofFinite G.edgeSet
  have hlen (e : G.edgeSet) : ((fun _ ↦ 1 : G.edgeSet → ℚ) e : k) ≠ 0 := by simp
  rw [← orthogonal_harmonicCochains o.tail o.head _ hlen]
  intro h hh
  rw [edgePairing_apply]
  refine sum_eq_zero fun e _ ↦ ?_
  by_cases he : G.IsBridge e.val
  · simp [apply_eq_zero_of_mem_harmonicCochains_of_isBridge hh he (hlen e)]
  · simp [hc e he]

variable [CharZero k]

/-- The harmonic projection of a cochain vanishes on every bridge. -/
@[simp]
theorem harmonicProjectionOnto_apply_of_isBridge (o : G.Orientation) (hpos : ∀ e, 0 < length e)
    (c : G.edgeSet → k) {e : G.edgeSet} (he : G.IsBridge e.val) :
    (harmonicProjectionOnto k o.tail o.head length hpos c : G.edgeSet → k) e = 0 :=
  apply_eq_zero_of_mem_harmonicCochains_of_isBridge (Submodule.coe_mem _) he
    (Rat.cast_ne_zero.2 (hpos e).ne')

/-- The harmonic projection of a cochain depends only on its values on the edges that are not
bridges. -/
theorem harmonicProjectionOnto_eq_of_forall_not_isBridge (o : G.Orientation)
    (hpos : ∀ e, 0 < length e) {c c' : G.edgeSet → k}
    (h : ∀ e : G.edgeSet, ¬G.IsBridge e.val → c e = c' e) :
    harmonicProjectionOnto k o.tail o.head length hpos c =
      harmonicProjectionOnto k o.tail o.head length hpos c' := by
  rw [← sub_eq_zero, ← map_sub, harmonicProjectionOnto_eq_zero_iff]
  exact mem_exactCochains_of_forall_not_isBridge o fun e he ↦ sub_eq_zero.2 (h e he)

end Orientation

end Graph
