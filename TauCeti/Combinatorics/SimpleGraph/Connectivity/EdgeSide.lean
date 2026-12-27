/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Data.Finset.Laminar
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.Sym.Sym2

/-!
# The two sides of an edge

For a simple graph `G` and vertices `u, v`, the side `G.edgeSide u v` is the finite set of
vertices still reachable from `u` after deleting the edge `s(u, v)`. Every vertex reachable from
`u` in `G` lies on the side of `u` or on the side of `v`, and the two sides are disjoint exactly
when `s(u, v)` is a bridge. In a tree, deleting an edge therefore splits the vertices into the two
sides of that edge: its fundamental partition.

In an acyclic graph the unique path between two vertices uses an edge exactly when that edge
separates them, so a path from a vertex on the side of `u` crosses `s(u, v)` exactly when it ends
off that side. These are the facts used to read off minimum cuts from weighted trees.

Three facts about deleting an edge need no finiteness. After deleting `s(u, v)`, every vertex
reachable from `u` is still reachable from `u` or from `v`. Every vertex `z ≠ r` reachable from `r`
is still reachable from some neighbour `y` of `r` after deleting `s(y, r)`
(`SimpleGraph.Reachable.exists_adj_reachable_deleteEdges`). And if deleting an edge `f` separates
two joined vertices `u`, `v`, then replacing `f` by the edge `uv` leaves the reachability relation
unchanged (`SimpleGraph.Reachable.reachable_deleteEdges_sup_edge_eq`); this is the exchange step
for spanning forests.

The side of `u` can also be recognized without walks: in a preconnected graph it is the unique set
containing `u` but not `v` that no other edge leaves (`SimpleGraph.edgeSide_eq_of_forall_adj`),
and `s(u, v)` is the only edge with one end on `G.edgeSide u v` and the other off it
(`SimpleGraph.Adj.eq_of_mem_edgeSide_of_notMem`). In a forest, distinct bridges at `v` have
disjoint far sides (`SimpleGraph.IsBridge.disjoint_edgeSide_of_adj`,
`SimpleGraph.IsAcyclic.pairwiseDisjoint_edgeSide_neighborFinset`), deleting `u` from
`G.edgeSide u v` leaves the union of the sides of neighbours `w ≠ v` of `u`
(`SimpleGraph.IsAcyclic.biUnion_edgeSide_erase_neighborFinset`, and in a tree
`SimpleGraph.IsTree.biUnion_edgeSide_neighborFinset`), and for an edge `uv`, membership in
`G.edgeSide u v` is characterized by distance (`SimpleGraph.IsAcyclic.mem_edgeSide_iff_dist_eq`).
This identifies the sides of a tree after local changes to its edges. In a tree, the bipartitions
given by the sides of two edges never cross (`SimpleGraph.IsTree.not_crosses_edgeSide`), so the
edges of a tree determine a non-crossing family of cuts. The main case needs only
preconnectedness: for two distinct edges, each lying on the other's chosen side, the sides do not
cross (`SimpleGraph.Preconnected.not_crosses_edgeSide_of_mem`).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v x : V}

namespace Walk

variable {s t : V}

/-- In an acyclic graph, a path uses an edge exactly when deleting that edge separates the
endpoints of the path. -/
theorem IsPath.mem_edges_iff_not_reachable_deleteEdges (hG : G.IsAcyclic) {p : G.Walk s t}
    (hp : p.IsPath) {e : Sym2 V} : e ∈ p.edges ↔ ¬(G.deleteEdges {e}).Reachable s t := by
  classical
  refine ⟨fun he ⟨q⟩ ↦ ?_, p.mem_edges_of_not_reachable_deleteEdges⟩
  -- A path avoiding `e` in the smaller graph is a second path from `s` to `t` in `G`.
  have hpq : p = q.toPath.val.mapLe (G.deleteEdges_le {e}) :=
    Subtype.ext_iff.mp ((hG.subsingleton_path s t).elim ⟨p, hp⟩ ⟨_, q.toPath.property.mapLe _⟩)
  rw [hpq, edges_mapLe_eq_edges] at he
  simpa using q.toPath.val.edges_subset_edgeSet he

end Walk

/-- After the edge `s(u, v)` is deleted, every vertex reachable from `u` is still reachable from
`u` or from `v`. -/
theorem Reachable.reachable_deleteEdges_or_reachable_deleteEdges (h : G.Reachable u x) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x := by
  -- An edge of `G` at a vertex other than `u` and `v` is not the deleted edge.
  obtain ⟨w, hw, hxw⟩ := h.symm.exists_mem_reachable_of_adj (W := {u, v})
    (H := G.deleteEdges {s(u, v)}) (fun y z hyz hy => deleteEdges_adj.2 ⟨hyz, fun he => hy <| by
      rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp⟩) (Set.mem_insert u _)
  rcases hw with rfl | rfl
  · exact .inl hxw.symm
  · exact .inr hxw.symm

/-- Every vertex `z ≠ r` reachable from `r` is still reachable from some neighbour `y` of `r` after
the edge `s(y, r)` is deleted. -/
theorem Reachable.exists_adj_reachable_deleteEdges {r z : V} (h : G.Reachable r z) (hz : z ≠ r) :
    ∃ y, G.Adj r y ∧ (G.deleteEdges {s(y, r)}).Reachable y z := by
  have hr := (reachable_iff_reflTransGen r z).mp h
  clear h
  induction hr with
  | refl => exact absurd rfl hz
  | @tail a b _ hab ih =>
    by_cases ha : a = r
    · exact ⟨b, ha ▸ hab, .rfl⟩
    obtain ⟨y, hy, hay⟩ := ih ha
    -- The edge `s(a, b)` avoids `r`, so it is not the deleted edge `s(y, r)`.
    refine ⟨y, hy, hay.trans (deleteEdges_adj.2 ⟨hab, fun he => ?_⟩).reachable⟩
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨-, rfl⟩ | ⟨rfl, -⟩
    exacts [hz rfl, ha rfl]

/-- **Exchanging a separating edge.** If `u` and `v` are joined in `G` but no longer once the edge
`f` is deleted, then deleting `f` and adding the edge `uv` does not change which vertices are
joined. -/
theorem Reachable.reachable_deleteEdges_sup_edge_eq {f : Sym2 V} (h : G.Reachable u v)
    (hnr : ¬(G.deleteEdges {f}).Reachable u v) :
    (G.deleteEdges {f} ⊔ edge u v).Reachable = G.Reachable := by
  obtain ⟨p⟩ := h
  have hfp := p.mem_edges_of_not_reachable_deleteEdges hnr
  have huv : u ≠ v := by rintro rfl; exact hnr .rfl
  have hle : G.deleteEdges {f} ≤ G.deleteEdges {f} ⊔ edge u v := le_sup_left
  have hadj : (G.deleteEdges {f} ⊔ edge u v).Adj u v :=
    (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, huv⟩))
  ext a b
  refine ⟨fun h ↦ ConnectedComponent.exact (h.apply_eq_apply fun x y hxy ↦ ?_),
    fun h ↦ ConnectedComponent.exact (h.apply_eq_apply fun x y hxy ↦ ?_)⟩
  · -- Every edge of the new graph joins vertices that are reachable in `G`.
    refine ConnectedComponent.sound ?_
    rcases (sup_adj ..).mp hxy with hxy | hxy
    · exact (deleteEdges_adj.mp hxy).1.reachable
    · rcases ((edge_adj ..).mp hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact p.reachable
      · exact p.reachable.symm
  · -- Every edge of `G` joins vertices that are reachable in the new graph.
    refine ConnectedComponent.sound ?_
    by_cases hxyf : s(x, y) = f
    · subst hxyf
      -- Both `u` and `v` are joined to `x` or to `y` without `f`; as `u` and `v` are not joined
      -- without `f`, one of them is joined to `x` and the other to `y`.
      have hx := p.fst_mem_support_of_mem_edges hfp
      have hu := Reachable.reachable_deleteEdges_or_reachable_deleteEdges (v := y)
        (p.reachable_of_mem_support hx p.start_mem_support)
      have hv := Reachable.reachable_deleteEdges_or_reachable_deleteEdges (v := y)
        (p.reachable_of_mem_support hx p.end_mem_support)
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact (hnr (hu.symm.trans hv)).elim
      · exact (hu.mono hle).trans (hadj.reachable.trans (hv.mono hle).symm)
      · exact (hv.mono hle).trans (hadj.reachable.symm.trans (hu.mono hle).symm)
      · exact (hnr (hu.symm.trans hv)).elim
    · exact ((deleteEdges_adj.mpr ⟨hxy, Set.notMem_singleton_iff.mpr hxyf⟩).reachable).mono hle

variable [Fintype V]

open scoped Classical in
/-- The side of `u` for the edge `s(u, v)`: the vertices still reachable from `u` after deleting
that edge. For a tree edge, `G.edgeSide u v` and `G.edgeSide v u` partition the vertices. -/
noncomputable def edgeSide (G : SimpleGraph V) (u v : V) : Finset V :=
  {x | (G.deleteEdges {s(u, v)}).Reachable u x}

/-- A vertex is on the side of `u` exactly when it is reachable from `u` without `s(u, v)`. -/
@[simp] theorem mem_edgeSide : x ∈ G.edgeSide u v ↔ (G.deleteEdges {s(u, v)}).Reachable u x := by
  simp [edgeSide]

/-- The side of `u` is the vertex set of the connected component of `u` after deleting
`s(u, v)`. -/
theorem coe_edgeSide :
    (G.edgeSide u v : Set V) = ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp := by
  ext x
  simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]

/-- A graph isomorphism carries each fundamental side to the corresponding side. This also
holds for non-edges and for graphs that are not trees. -/
@[simp]
theorem Iso.map_edgeSide {W : Type*} [Fintype W] {H : SimpleGraph W} (e : G ≃g H)
    (u v : V) : (G.edgeSide u v).map e.toEquiv.toEmbedding = H.edgeSide (e u) (e v) := by
  classical
  have hd (x : V) : (H.deleteEdges {s(e u, e v)}).Reachable (e u) (e x) ↔
      (G.deleteEdges {s(u, v)}).Reachable u x := by
    simpa using (e.deleteEdges {s(u, v)}).reachable_iff (u := u) (v := x)
  apply Finset.ext
  intro y
  constructor
  · rintro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact mem_edgeSide.mpr ((hd x).mpr (mem_edgeSide.mp hx))
  · obtain ⟨x, rfl⟩ := e.surjective y
    intro hx
    exact Finset.mem_map.mpr ⟨x, mem_edgeSide.mpr ((hd x).mp (mem_edgeSide.mp hx)), rfl⟩

/-- Each end of an edge lies on its own side. -/
theorem self_mem_edgeSide (G : SimpleGraph V) (u v : V) : u ∈ G.edgeSide u v :=
  mem_edgeSide.mpr .rfl

/-- A vertex whose only neighbour is `v` is alone on its side of the edge to `v`. -/
theorem edgeSide_eq_singleton (h : ∀ y, G.Adj u y → y = v) : G.edgeSide u v = {u} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨self_mem_edgeSide G u v, fun x hx ↦ ?_⟩
  obtain ⟨p⟩ := mem_edgeSide.mp hx
  cases p with
  | nil => rfl
  | cons hadj _ =>
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hadj
    exact (hne (by rw [h _ hadj]; exact Set.mem_singleton _)).elim

/-- The far end of an edge is off the near side exactly when the edge is a bridge. -/
theorem notMem_edgeSide_iff : v ∉ G.edgeSide u v ↔ G.IsBridge s(u, v) := by
  rw [mem_edgeSide, isBridge_iff]

/-- The far end of a bridge is not on the near side. -/
theorem IsBridge.notMem_edgeSide (h : G.IsBridge s(u, v)) : v ∉ G.edgeSide u v :=
  notMem_edgeSide_iff.mpr h

/-- Two vertices on a common side of `s(u, v)` remain reachable after deleting it. -/
theorem reachable_deleteEdges_of_mem_edgeSide {y : V} (hx : x ∈ G.edgeSide u v)
    (hy : y ∈ G.edgeSide u v) : (G.deleteEdges {s(u, v)}).Reachable x y :=
  (mem_edgeSide.mp hx).symm.trans (mem_edgeSide.mp hy)

/-- Every vertex reachable from `u` lies on the side of `u` or the side of `v` for `s(u, v)`. -/
theorem Reachable.mem_edgeSide_or_mem_edgeSide (h : G.Reachable u x) :
    x ∈ G.edgeSide u v ∨ x ∈ G.edgeSide v u := by
  rw [mem_edgeSide, mem_edgeSide, Sym2.eq_swap (a := v)]
  exact h.reachable_deleteEdges_or_reachable_deleteEdges

/-- The two sides of a bridge are disjoint. -/
theorem IsBridge.disjoint_edgeSide (h : G.IsBridge s(u, v)) :
    Disjoint (G.edgeSide u v) (G.edgeSide v u) := by
  refine Finset.disjoint_left.mpr fun x hu hv ↦ h.notMem_edgeSide ?_
  rw [mem_edgeSide, Sym2.eq_swap] at hv
  exact mem_edgeSide.mpr ((mem_edgeSide.mp hu).trans hv.symm)

/-- In a preconnected graph, the side of `v` for a bridge `s(u, v)` is the complement of the side
of `u`. -/
theorem IsBridge.compl_edgeSide [DecidableEq V] (hG : G.Preconnected) (h : G.IsBridge s(u, v)) :
    (G.edgeSide u v)ᶜ = G.edgeSide v u := by
  ext x
  rw [Finset.mem_compl]
  refine ⟨fun hx ↦ ((hG u x).mem_edgeSide_or_mem_edgeSide).resolve_left hx, fun hx hu ↦ ?_⟩
  exact Finset.disjoint_left.mp h.disjoint_edgeSide hu hx

/-- An edge other than `s(u, v)` has both of its ends on the side of `u`, or neither. -/
theorem Adj.mem_edgeSide_iff {y z : V} (h : G.Adj y z) (he : s(y, z) ≠ s(u, v)) :
    y ∈ G.edgeSide u v ↔ z ∈ G.edgeSide u v := by
  have hadj : (G.deleteEdges {s(u, v)}).Adj y z := deleteEdges_adj.mpr ⟨h, he⟩
  exact ⟨fun hy ↦ mem_edgeSide.mpr ((mem_edgeSide.mp hy).trans hadj.reachable),
    fun hz ↦ mem_edgeSide.mpr ((mem_edgeSide.mp hz).trans hadj.reachable.symm)⟩

/-- An edge whose ends both differ from `v` has both ends on the side of `u` for `s(u, v)`, or
neither. -/
theorem Adj.mem_edgeSide_iff_of_ne {y z : V} (h : G.Adj y z) (hy : y ≠ v) (hz : z ≠ v) :
    y ∈ G.edgeSide u v ↔ z ∈ G.edgeSide u v :=
  h.mem_edgeSide_iff <| (Sym2.ne_of_mem_notMem (Sym2.mem_mk_right u v) <| by
    simpa only [Sym2.mem_iff, not_or] using ⟨hy.symm, hz.symm⟩).symm

/-- The side of `u` for `s(u, v)` is contained in every set that contains `u` and that no edge
other than `s(u, v)` leaves. -/
theorem edgeSide_subset {S : Finset V} (hu : u ∈ S)
    (hS : ∀ ⦃y z : V⦄, G.Adj y z → s(y, z) ≠ s(u, v) → y ∈ S → z ∈ S) : G.edgeSide u v ⊆ S := by
  intro x hx
  have h := (reachable_iff_reflTransGen _ _).mp (mem_edgeSide.mp hx)
  clear hx
  induction h with
  | refl => exact hu
  | tail _ hyz ih =>
    obtain ⟨hyz, hne⟩ := deleteEdges_adj.mp hyz
    exact hS hyz hne ih

/-- In a preconnected graph, a set containing `u` but not `v`, such that no edge other than
`s(u, v)` has exactly one end in it, is the side of `u` for `s(u, v)`. -/
theorem edgeSide_eq_of_forall_adj (hG : G.Preconnected) {S : Finset V} (hu : u ∈ S) (hv : v ∉ S)
    (hS : ∀ ⦃y z : V⦄, G.Adj y z → s(y, z) ≠ s(u, v) → (y ∈ S ↔ z ∈ S)) :
    G.edgeSide u v = S := by
  classical
  refine (edgeSide_subset hu fun _ _ hyz hne ↦ (hS hyz hne).mp).antisymm fun x hx ↦ ?_
  refine ((hG u x).mem_edgeSide_or_mem_edgeSide (v := v)).resolve_right fun hxv ↦ ?_
  -- The side of `v` stays outside `S`, since only `s(u, v)` leaves `S`.
  have hsub : G.edgeSide v u ⊆ Sᶜ := by
    refine edgeSide_subset (by simpa using hv) fun y z hyz hne hy ↦ ?_
    rw [Sym2.eq_swap (a := v)] at hne
    exact Finset.mem_compl.mpr fun hz ↦ Finset.mem_compl.mp hy ((hS hyz hne).mpr hz)
  simpa [hx] using hsub hxv

/-- If `s(y, r)` is a bridge, every other neighbour of `r` lies off the side of `y`. -/
theorem IsBridge.notMem_edgeSide_of_adj {r y z : V} (h : G.IsBridge s(y, r)) (hz : G.Adj r z)
    (hzy : z ≠ y) : z ∉ G.edgeSide y r := by
  have hne : s(z, r) ≠ s(r, y) :=
    Sym2.ne_of_mem_notMem (Sym2.mem_mk_left z r) <| by
      simpa only [Sym2.mem_iff, not_or] using ⟨hz.ne.symm, hzy⟩
  exact fun hz' ↦ Finset.disjoint_left.mp h.disjoint_edgeSide hz'
    ((hz.symm.mem_edgeSide_iff hne).mpr (self_mem_edgeSide G r y))

/-- Every vertex `z ≠ r` reachable from `r` lies on the side of some neighbour `y` of `r` for the
edge `s(y, r)`. -/
theorem Reachable.exists_adj_mem_edgeSide {r z : V} (h : G.Reachable r z) (hz : z ≠ r) :
    ∃ y, G.Adj r y ∧ z ∈ G.edgeSide y r :=
  (h.exists_adj_reachable_deleteEdges hz).imp fun _ hy => ⟨hy.1, mem_edgeSide.2 hy.2⟩

/-- **Edge sides facing each other do not cross.** In a preconnected graph, let `s(a, b)` and
`s(c, d)` be distinct edges such that `c` lies on the side of `a` and `a` on the side of `c`.
Under these hypotheses the two sides cover all of `V`, so `G.edgeSide a b` and `G.edgeSide c d`
do not cross. -/
theorem Preconnected.not_crosses_edgeSide_of_mem (hG : G.Preconnected) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hne : s(a, b) ≠ s(c, d)) (hc : c ∈ G.edgeSide a b)
    (ha : a ∈ G.edgeSide c d) : ¬(G.edgeSide a b).Crosses (G.edgeSide c d) := by
  classical
  have hd : d ∈ G.edgeSide a b := (hcd.mem_edgeSide_iff hne.symm).mp hc
  have hb : b ∈ G.edgeSide c d := (hab.mem_edgeSide_iff hne).mp ha
  have hsub : G.edgeSide b a ⊆ G.edgeSide a b ∪ G.edgeSide c d := by
    refine edgeSide_subset (Finset.mem_union_right _ hb) fun y z hyz hne' hy ↦ ?_
    rw [Sym2.eq_swap (a := b)] at hne'
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union_left _ ((hyz.mem_edgeSide_iff hne').mp hy)
    · by_cases hyab : y ∈ G.edgeSide a b
      · exact Finset.mem_union_left _ ((hyz.mem_edgeSide_iff hne').mp hyab)
      · have hne'' : s(y, z) ≠ s(c, d) := by
          rintro h
          rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [hyab hc, hyab hd]
        exact Finset.mem_union_right _ ((hyz.mem_edgeSide_iff hne'').mp hy)
  intro h
  obtain ⟨-, -, -, x, hxab, hxcd⟩ := Finset.crosses_def.mp h
  rcases (hG a x).mem_edgeSide_or_mem_edgeSide (v := b) with hx | hx
  · exact hxab hx
  · rcases Finset.mem_union.mp (hsub hx) with hx | hx
    exacts [hxab hx, hxcd hx]

/-- In a tree, the sides of two edges never cross: the bipartitions obtained by deleting tree
edges form a non-crossing family. -/
theorem IsTree.not_crosses_edgeSide (hG : G.IsTree) {a b c d : V} (hab : G.Adj a b)
    (hcd : G.Adj c d) : ¬(G.edgeSide a b).Crosses (G.edgeSide c d) := by
  classical
  have hpre := hG.connected.preconnected
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic
  have hcompl {y z : V} (h : G.Adj y z) : (G.edgeSide y z)ᶜ = G.edgeSide z y :=
    (hbr h).compl_edgeSide hpre
  by_cases hsame : s(a, b) = s(c, d)
  · -- The two sides are equal or complementary.
    rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h
      obtain ⟨-, ⟨x, hx, hx'⟩, -⟩ := Finset.crosses_def.mp h
      exact hx' hx
    · intro h
      obtain ⟨⟨x, hx, hx'⟩, -⟩ := Finset.crosses_def.mp h
      exact Finset.disjoint_left.mp (hbr hab).disjoint_edgeSide hx hx'
  have hne₁ : s(a, b) ≠ s(d, c) := by rwa [Sym2.eq_swap (a := d)]
  have hne₂ : s(b, a) ≠ s(c, d) := by rwa [Sym2.eq_swap (a := b)]
  have hne₃ : s(b, a) ≠ s(d, c) := by rwa [Sym2.eq_swap (a := b), Sym2.eq_swap (a := d)]
  rcases (hpre a c).mem_edgeSide_or_mem_edgeSide (v := b) with hc | hc <;>
    rcases (hpre c a).mem_edgeSide_or_mem_edgeSide (v := d) with ha | ha
  · exact hpre.not_crosses_edgeSide_of_mem hab hcd hsame hc ha
  · have hd : d ∈ G.edgeSide a b := (hcd.mem_edgeSide_iff (Ne.symm hsame)).mp hc
    rw [← Finset.crosses_compl_right, hcompl hcd]
    exact hpre.not_crosses_edgeSide_of_mem hab hcd.symm hne₁ hd ha
  · have hb : b ∈ G.edgeSide c d := (hab.mem_edgeSide_iff hsame).mp ha
    rw [← Finset.crosses_compl_left, hcompl hab]
    exact hpre.not_crosses_edgeSide_of_mem hab.symm hcd hne₂ hc hb
  · have hd : d ∈ G.edgeSide b a := (hcd.mem_edgeSide_iff (Ne.symm hne₂)).mp hc
    have hb : b ∈ G.edgeSide d c := (hab.mem_edgeSide_iff hne₁).mp ha
    rw [← Finset.crosses_compl_left, ← Finset.crosses_compl_right, hcompl hab, hcompl hcd]
    exact hpre.not_crosses_edgeSide_of_mem hab.symm hcd.symm hne₃ hd hb

namespace Walk

variable {s t : V}

/-- In an acyclic graph, a path starting on the side of `u` uses the edge `s(u, v)` exactly when
it ends off that side. -/
theorem IsPath.mem_edges_iff_notMem_edgeSide (hG : G.IsAcyclic) {p : G.Walk s t} (hp : p.IsPath)
    (hs : s ∈ G.edgeSide u v) : s(u, v) ∈ p.edges ↔ t ∉ G.edgeSide u v := by
  rw [hp.mem_edges_iff_not_reachable_deleteEdges hG, mem_edgeSide]
  exact not_congr ⟨(mem_edgeSide.mp hs).trans, (mem_edgeSide.mp hs).symm.trans⟩

end Walk

/-- The only edge leaving the side of `u` for `s(u, v)` is `s(u, v)` itself: if `a` lies on the
side of `u`, `b` lies off it, and `a` is adjacent to `b`, then `a = u` and `b = v`. -/
theorem Adj.eq_of_mem_edgeSide_of_notMem {a b : V} (hab : G.Adj a b)
    (ha : a ∈ G.edgeSide u v) (hb : b ∉ G.edgeSide u v) : a = u ∧ b = v := by
  have he : s(a, b) = s(u, v) := by
    by_contra hne
    exact hb ((hab.mem_edgeSide_iff hne).mp ha)
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (hb (self_mem_edgeSide G b a)).elim

/-- If `s(u₁, v)` and `s(u₂, v)` are bridges at `v` with `u₁ ≠ u₂` and `v` adjacent to `u₂`,
their far sides are disjoint. -/
theorem IsBridge.disjoint_edgeSide_of_adj {u₁ u₂ : V} (h₁ : G.IsBridge s(u₁, v))
    (h₂ : G.IsBridge s(u₂, v)) (hu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) :
    Disjoint (G.edgeSide u₁ v) (G.edgeSide u₂ v) := by
  classical
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  obtain ⟨q⟩ := mem_edgeSide.mp hz₂
  have hne_v : ∀ w ∈ q.support, w ≠ v := by
    intro w hw h
    subst h
    exact h₂.notMem_edgeSide (mem_edgeSide.mpr (q.takeUntil w hw).reachable)
  have hstep : ∀ {a b : V} (p : (G.deleteEdges {s(u₂, v)}).Walk a b),
      (∀ w ∈ p.support, w ≠ v) → (a ∈ G.edgeSide u₁ v ↔ b ∈ G.edgeSide u₁ v) := by
    intro a b p
    induction p with
    | nil => intro _; exact Iff.rfl
    | @cons a b c hab p ih =>
      intro hp
      have ha := hp a (Walk.start_mem_support _)
      have hb := hp b (by simp)
      exact ((deleteEdges_adj.mp hab).1.mem_edgeSide_iff_of_ne ha hb).trans
        (ih fun w hw ↦ hp w (by simp [hw]))
  exact h₁.notMem_edgeSide_of_adj hu₂ hne.symm ((hstep q hne_v).mpr hz₁)

/-- In a finite acyclic graph, the sides of the neighbours of `v` are pairwise disjoint. -/
theorem IsAcyclic.pairwiseDisjoint_edgeSide_neighborFinset (hG : G.IsAcyclic) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.neighborFinset v : Set V).PairwiseDisjoint (fun u ↦ G.edgeSide u v) := by
  intro u₁ hu₁ u₂ hu₂ hne
  have h₁ := (mem_neighborFinset G v u₁).mp hu₁
  have h₂ := (mem_neighborFinset G v u₂).mp hu₂
  exact (isAcyclic_iff_forall_adj_isBridge.mp hG h₁.symm).disjoint_edgeSide_of_adj
    (isAcyclic_iff_forall_adj_isBridge.mp hG h₂.symm) h₂ hne

/-- In a finite acyclic graph, deleting `u` from `G.edgeSide u v` leaves the union of the sides
`G.edgeSide w u` over neighbours `w ≠ v` of `u`. -/
theorem IsAcyclic.biUnion_edgeSide_erase_neighborFinset [DecidableEq V] (hG : G.IsAcyclic)
    (u v : V) [Fintype (G.neighborSet u)] :
    ((G.neighborFinset u).erase v).biUnion (fun w ↦ G.edgeSide w u) =
      (G.edgeSide u v).erase u := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset]
  constructor
  · rintro ⟨w, ⟨hwv, huw⟩, hzw⟩
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG huw.symm
    refine ⟨fun h ↦ hbr.notMem_edgeSide (h ▸ hzw), ?_⟩
    obtain ⟨q⟩ := mem_edgeSide.mp hzw
    have hne_u : ∀ a ∈ q.support, a ≠ u := by
      intro a ha h
      subst h
      exact hbr.notMem_edgeSide (mem_edgeSide.mpr (q.takeUntil a ha).reachable)
    have hq : (G.deleteEdges {s(u, v)}).Reachable w z :=
      ⟨q.transfer _ fun e he ↦ by
        rw [edgeSet_deleteEdges]
        refine ⟨edgeSet_mono (G.deleteEdges_le _) (q.edges_subset_edgeSet he), ?_⟩
        rintro rfl
        exact hne_u u (q.fst_mem_support_of_mem_edges he) rfl⟩
    have hadj : (G.deleteEdges {s(u, v)}).Adj u w := deleteEdges_adj.mpr ⟨huw, fun he ↦ by
      rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hwv rfl, huw.ne rfl]⟩
    exact mem_edgeSide.mpr (hadj.reachable.trans hq)
  · rintro ⟨hzu, hzv⟩
    obtain ⟨w, huw, hzw⟩ := (mem_edgeSide.mp hzv).exists_adj_reachable_deleteEdges hzu
    obtain ⟨huw, hne⟩ := deleteEdges_adj.mp huw
    refine ⟨w, ⟨fun h ↦ hne (h ▸ rfl), huw⟩, mem_edgeSide.mpr ?_⟩
    exact hzw.mono (deleteEdges_mono (G.deleteEdges_le _))

/-- In a finite tree, the sides of the neighbours of `v` cover every vertex other than `v`. -/
theorem IsTree.biUnion_edgeSide_neighborFinset [DecidableEq V] (hG : G.IsTree) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.neighborFinset v).biUnion (fun u ↦ G.edgeSide u v) = Finset.univ.erase v := by
  have hself : G.edgeSide v v = Finset.univ := by
    ext z
    simp only [mem_edgeSide, Finset.mem_univ, iff_true]
    have hdel : G.deleteEdges {s(v, v)} = G :=
      deleteEdges_eq_self.mpr (Set.disjoint_singleton_right.mpr (by simp))
    rw [hdel]
    exact hG.connected v z
  rw [← Finset.erase_eq_of_notMem (G.notMem_neighborFinset_self v),
    hG.isAcyclic.biUnion_edgeSide_erase_neighborFinset v v, hself]

/-- In a finite forest, for an edge `uv`, a vertex `x` lies on the side of `u` exactly when `x`
is at distance `G.dist u x + 1` from `v`. -/
theorem IsAcyclic.mem_edgeSide_iff_dist_eq (hG : G.IsAcyclic) (huv : G.Adj u v) :
    x ∈ G.edgeSide u v ↔ G.dist v x = G.dist u x + 1 := by
  classical
  have hfwd : ∀ {a b : V}, G.Adj a b → x ∈ G.edgeSide a b → G.dist b x = G.dist a x + 1 := by
    intro a b hab hx
    have hreach : G.Reachable a x := (mem_edgeSide.mp hx).mono (G.deleteEdges_le _)
    obtain ⟨p, hp, hpdist⟩ := hreach.exists_path_of_dist
    obtain ⟨q, hq, hqdist⟩ := (hab.reachable.symm.trans hreach).exists_path_of_dist
    have hb : b ∉ p.support := fun hb ↦ by
      have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG hab
      have he : s(a, b) ∈ (p.takeUntil b hb).edges :=
        ((hp.takeUntil hb).mem_edges_iff_notMem_edgeSide hG
          (self_mem_edgeSide G a b)).mpr hbr.notMem_edgeSide
      exact ((hp.mem_edges_iff_notMem_edgeSide hG (self_mem_edgeSide G a b)).mp
        (by rw [← p.take_spec hb, Walk.edges_append]; exact List.mem_append_left _ he)) hx
    have heq : q = Walk.cons hab.symm p := congrArg Subtype.val <|
      (hG.subsingleton_path b x).elim ⟨q, hq⟩ ⟨_, hp.cons hb⟩
    rw [← hqdist, heq, Walk.length_cons, hpdist]
  refine ⟨hfwd huv, fun hdist ↦ ?_⟩
  have hreach : G.Reachable v x := by
    by_contra hnr
    have := G.dist_eq_zero_of_not_reachable hnr
    omega
  rcases (huv.reachable.trans hreach).mem_edgeSide_or_mem_edgeSide (v := v) with hx | hx
  · exact hx
  · have := hfwd huv.symm hx
    omega

end SimpleGraph
