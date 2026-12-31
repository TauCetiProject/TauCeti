/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.ConnectedFamily
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Labelled partitions of a multigraph

A partition of the vertices of a multigraph `G` is recorded as a labelling `p : V(G) → ι`. Its
parts are the fibres `Graph.labelPart p i`, some of which may be empty: this is convenient when
parts are merged, since the labels then stay the same. An edge of `G` either lies inside a part or
joins the parts of two distinct labels. Applying `p` to the two ends of an edge gives an unordered
pair of labels, and the edges cut by the partition, the edges joining two given parts and the edges
leaving a part are all described by this pair. The quotient of `G` by the labelling is the simple
graph `G.toSimpleGraph.map p` on the labels, whose edges are described by
`Graph.mem_edgeSet_map_toSimpleGraph`.

## Main definitions

* `Graph.labelPart`: the vertices with a given label.
* `Graph.labelCut`: the edges whose ends have different labels.
* `Graph.IsConnectedLabeling`: every nonempty part is connected.

## Main results

* `Graph.labelCut_eq_image`, `Graph.edgesBetween_labelPart`, `Graph.edgeCut_labelPart`: the edges
  cut by a labelling, joining two parts and leaving a part, by the labels of their ends. The lemmas
  `Graph.ncard_labelCut_eq_card_filter`, `Graph.ncard_edgesBetween_labelPart_eq_card_filter` and
  `Graph.ncard_edgeCut_labelPart_eq_card_filter` count them.
* `Graph.ncard_labelCut_comp_add_sum_le`: a bound on the number of edges cut after relabelling along
  an idempotent map of the labels.
* `Graph.sum_ncard_edgeCut_labelPart`: the numbers of edges leaving the parts add up to twice the
  number of cut edges.
* `Graph.two_mul_ncard_labelCut_id_le`: a bound on the number of non-loop edges by the degrees.
* `Graph.IsConnectedLabeling.comp`: merging parts along edges keeps a labelling connected.
* `Graph.IsConnectedLabeling.isConnectedFamily`: any finite set of nonempty parts of a connected
  labelling is a connected family.
* `Graph.IsConnectedFamily.exists_isConnectedLabeling`: some connected labelling labels the
  vertices of each member `A` of a connected family by `A`.
* `Graph.image_edgeSet_quotientGraph_subset`: if the vertices of each member of a family are
  labelled by that member, the quotient graph of the family is part of the quotient by the
  labelling.
-/

public section

open Set
open scoped Finset

namespace Graph

variable {V E ι κ : Type*} {G : Graph V E} {p : V(G) → ι} {i j : ι}

/-! ### Parts -/

/-- The part of a labelling `p` of the vertices of a multigraph with label `i`: the set of vertices
labelled `i`. It may be empty. -/
def labelPart (p : V(G) → ι) (i : ι) : Set V := Subtype.val '' (p ⁻¹' {i})

theorem labelPart_def (p : V(G) → ι) (i : ι) : labelPart p i = Subtype.val '' (p ⁻¹' {i}) := (rfl)

@[simp]
theorem mem_labelPart {x : V} : x ∈ labelPart p i ↔ ∃ h : x ∈ V(G), p ⟨x, h⟩ = i := by
  simp [labelPart]

theorem labelPart_subset (p : V(G) → ι) (i : ι) : labelPart p i ⊆ V(G) :=
  fun _ hx ↦ (mem_labelPart.mp hx).1

@[simp]
theorem labelPart_nonempty_iff : (labelPart p i).Nonempty ↔ i ∈ range p := by
  simp [labelPart, Set.Nonempty]

theorem pairwise_disjoint_labelPart (p : V(G) → ι) :
    Pairwise (Function.onFun Disjoint (labelPart p)) := fun _ _ hij ↦
  disjoint_image_of_injective Subtype.val_injective (pairwise_disjoint_fiber p hij)

/-- Relabelling along `f` merges the parts whose labels have the same image. -/
theorem labelPart_comp (f : ι → κ) (p : V(G) → ι) (a : κ) :
    labelPart (f ∘ p) a = ⋃ i ∈ f ⁻¹' {a}, labelPart p i := by
  ext x
  simp

/-- After relabelling along `f`, the part of a label that is not a value of `f` is empty. -/
theorem labelPart_comp_eq_empty {f : ι → κ} {a : κ} (ha : a ∉ range f) (p : V(G) → ι) :
    labelPart (f ∘ p) a = ∅ := by
  rw [labelPart_comp, preimage_singleton_eq_empty.mpr ha, biUnion_empty]

/-- The parts of the labelling of the vertices by themselves are the singletons. -/
@[simp]
theorem labelPart_id (x : V(G)) : labelPart id x = {x.val} := by
  simp [labelPart]

/-- The number of vertices of a part, as the number of vertices with the given label. -/
theorem ncard_labelPart_eq_card_filter [Fintype V(G)] [DecidableEq ι] (p : V(G) → ι) (i : ι) :
    (labelPart p i).ncard = #{x : V(G) | p x = i} := by
  rw [labelPart_def, ncard_image_of_injective _ Subtype.val_injective, ← ncard_coe_finset,
    Finset.coe_filter_univ]
  simp only [preimage, mem_singleton_iff]

/-! ### Edges and labels -/

/-- The edges cut by a labelling: those whose ends have different labels. -/
def labelCut (G : Graph V E) (p : V(G) → ι) : Set E :=
  {e | ∃ x y : V(G), G.IsLink e x y ∧ p x ≠ p y}

@[simp]
theorem mem_labelCut {e : E} : e ∈ G.labelCut p ↔ ∃ x y : V(G), G.IsLink e x y ∧ p x ≠ p y :=
  Iff.rfl

/-- An edge with ends `x` and `y` is cut when `x` and `y` have different labels. -/
theorem IsLink.mem_labelCut_iff {e : E} {x y : V(G)} (h : G.IsLink e x y) :
    e ∈ G.labelCut p ↔ p x ≠ p y := by
  refine ⟨fun ⟨u, v, huv, hne⟩ ↦ ?_, fun hne ↦ ⟨x, y, h, hne⟩⟩
  obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := h.eq_and_eq_or_eq_and_eq huv
  · rwa [Subtype.ext hx, Subtype.ext hy]
  · rw [Subtype.ext hx, Subtype.ext hy]
    exact hne.symm

theorem labelCut_subset_edgeSet (G : Graph V E) (p : V(G) → ι) : G.labelCut p ⊆ E(G) :=
  fun _ ⟨_, _, h, _⟩ ↦ h.edge_mem

/-- The labelling of the vertices by themselves cuts the edges with distinct ends, that is, the
non-loop edges. -/
theorem labelCut_id : G.labelCut (id : V(G) → V(G)) = {e | ∃ x y, G.IsLink e x y ∧ x ≠ y} := by
  ext e
  refine ⟨fun ⟨x, y, hxy, hne⟩ ↦ ⟨x, y, hxy, Subtype.coe_ne_coe.mpr hne⟩, fun ⟨x, y, hxy, hne⟩ ↦ ?_⟩
  exact ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy, Subtype.coe_ne_coe.mp hne⟩

/-- Relabelling along a map `f` cuts no new edges. -/
theorem labelCut_comp_subset (f : ι → κ) (p : V(G) → ι) : G.labelCut (f ∘ p) ⊆ G.labelCut p :=
  fun _ ⟨x, y, hxy, hne⟩ ↦ ⟨x, y, hxy, fun h ↦ hne (congrArg f h)⟩

/-- An edge is cut when the labels of its two ends form a pair off the diagonal. -/
theorem labelCut_eq_image (p : V(G) → ι) :
    G.labelCut p = Subtype.val '' {e : E(G) | ¬ ((G.edgeEnds e).map p).IsDiag} := by
  ext e
  constructor
  · rintro ⟨x, y, hxy, hne⟩
    refine ⟨⟨e, hxy.edge_mem⟩, ?_, rfl⟩
    rw [mem_ofPred_eq, (G.edgeEnds_eq_iff_isLink _ x y).mpr hxy]
    simpa using hne
  · rintro ⟨e, he, rfl⟩
    rw [mem_ofPred_eq] at he
    induction hz : G.edgeEnds e with
    | mk x y => exact ⟨x, y, (G.edgeEnds_eq_iff_isLink _ x y).mp hz, by simpa [hz] using he⟩

/-- An edge joins the parts labelled `i` and `j` when `i` and `j` are the labels of its two
ends. -/
theorem edgesBetween_labelPart (p : V(G) → ι) (i j : ι) :
    G.edgesBetween (labelPart p i) (labelPart p j) =
      Subtype.val '' {e : E(G) | (G.edgeEnds e).map p = s(i, j)} := by
  ext e
  rw [mem_edgesBetween]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨hxG, rfl⟩ := mem_labelPart.mp hx
    obtain ⟨hyG, rfl⟩ := mem_labelPart.mp hy
    refine ⟨⟨e, hxy.edge_mem⟩, ?_, rfl⟩
    rw [mem_ofPred_eq, (G.edgeEnds_eq_iff_isLink _ ⟨x, hxG⟩ ⟨y, hyG⟩).mpr hxy, Sym2.map_mk]
  · rintro ⟨e, he, rfl⟩
    rw [mem_ofPred_eq] at he
    induction hz : G.edgeEnds e with
    | mk x y =>
      have hxy := (G.edgeEnds_eq_iff_isLink _ x y).mp hz
      rw [hz, Sym2.map_mk, Sym2.eq_iff] at he
      obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := he
      · exact ⟨x, mem_labelPart.mpr ⟨x.property, hx⟩, y, mem_labelPart.mpr ⟨y.property, hy⟩, hxy⟩
      · exact ⟨y, mem_labelPart.mpr ⟨y.property, hy⟩, x, mem_labelPart.mpr ⟨x.property, hx⟩,
          hxy.symm⟩

/-- An edge leaves the part labelled `i` when its ends have different labels and one of these
labels is `i`. -/
theorem edgeCut_labelPart (p : V(G) → ι) (i : ι) :
    G.edgeCut (labelPart p i) = Subtype.val ''
      {e : E(G) | ¬ ((G.edgeEnds e).map p).IsDiag ∧ i ∈ (G.edgeEnds e).map p} := by
  ext e
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
  by_cases he : e ∈ E(G)
  · rw [labelPart_def, ← edgeEnds_crosses_iff_mem_edgeCut G ⟨e, he⟩]
    induction hz : G.edgeEnds ⟨e, he⟩ with
    | mk x y =>
      simp only [he, exists_true_left, hz, Sym2.crosses_mk_iff, mem_preimage, mem_singleton_iff,
        Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.mem_iff]
      grind
  · exact iff_of_false (fun h ↦ he (G.edgeCut_subset_edgeSet h)) fun h ↦ he h.1

section Counting

variable [Fintype E(G)] [DecidableEq ι]

/-- The number of edges cut by a labelling, as the number of edges whose ends carry a pair of
distinct labels. -/
theorem ncard_labelCut_eq_card_filter (p : V(G) → ι) :
    (G.labelCut p).ncard = #{e : E(G) | ¬ ((G.edgeEnds e).map p).IsDiag} := by
  rw [labelCut_eq_image, ncard_image_of_injective _ Subtype.val_injective,
    ← ncard_coe_finset, Finset.coe_filter_univ]

/-- The number of edges joining the parts labelled `i` and `j`, as the number of edges whose ends
carry the labels `i` and `j`. -/
theorem ncard_edgesBetween_labelPart_eq_card_filter (p : V(G) → ι) (i j : ι) :
    (G.edgesBetween (labelPart p i) (labelPart p j)).ncard =
      #{e : E(G) | (G.edgeEnds e).map p = s(i, j)} := by
  rw [edgesBetween_labelPart, ncard_image_of_injective _ Subtype.val_injective,
    ← ncard_coe_finset, Finset.coe_filter_univ]

/-- The number of edges leaving the part labelled `i`, as the number of edges whose ends carry a
pair of distinct labels, one of which is `i`. -/
theorem ncard_edgeCut_labelPart_eq_card_filter (p : V(G) → ι) (i : ι) :
    (G.edgeCut (labelPart p i)).ncard =
      #{e : E(G) | ¬ ((G.edgeEnds e).map p).IsDiag ∧ i ∈ (G.edgeEnds e).map p} := by
  rw [edgeCut_labelPart, ncard_image_of_injective _ Subtype.val_injective,
    ← ncard_coe_finset, Finset.coe_filter_univ]

end Counting

/-- For an idempotent map `f` of the labels, the number of edges cut after relabelling along `f`,
plus the sum over the labels `i` with `f i ≠ i` of the number of edges joining the part labelled `i`
to the part labelled `f i`, is at most the number of edges cut before. -/
theorem ncard_labelCut_comp_add_sum_le [Finite E(G)] [Fintype ι] [DecidableEq ι] (p : V(G) → ι)
    {f : ι → ι} (hf : ∀ i, f (f i) = f i) :
    (G.labelCut (f ∘ p)).ncard +
      ∑ i with f i ≠ i, (G.edgesBetween (labelPart p i) (labelPart p (f i))).ncard ≤
        (G.labelCut p).ncard := by
  classical
  have := Fintype.ofFinite E(G)
  simp_rw [ncard_labelCut_eq_card_filter, ncard_edgesBetween_labelPart_eq_card_filter,
    ← Sym2.map_map]
  rw [← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun e he ↦ ?_
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at he ⊢
    obtain he | ⟨i, hi, he⟩ := he
    · exact fun h ↦ he h.map
    · simpa [he] using Ne.symm hi
  · refine Finset.disjoint_left.mpr fun e he he' ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    obtain ⟨i, -, he'⟩ := he'
    simp [he', hf i] at he
  · intro i hi j hj hne
    refine Finset.disjoint_left.mpr fun e he he' ↦ hne ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
      Finset.mem_filter] at hi hj he he'
    grind [Sym2.eq_iff]

/-- The numbers of edges leaving the parts of a labelling add up to twice the number of cut edges,
since every cut edge leaves two parts. -/
theorem sum_ncard_edgeCut_labelPart [Finite E(G)] [Fintype ι] (p : V(G) → ι) :
    ∑ i, (G.edgeCut (labelPart p i)).ncard = 2 * (G.labelCut p).ncard := by
  classical
  have := Fintype.ofFinite E(G)
  simp_rw [ncard_edgeCut_labelPart_eq_card_filter, ncard_labelCut_eq_card_filter,
    ← Finset.filter_filter, Finset.card_filter _ (Finset.filter _ Finset.univ)]
  rw [Finset.sum_comm, mul_comm 2]
  refine Finset.sum_const_nat fun e he ↦ ?_
  rw [← Finset.card_filter, ← Sym2.card_toFinset_of_not_isDiag _ (Finset.mem_filter.mp he).2]
  congr 1
  ext i
  simp

/-- Twice the number of non-loop edges is at most the number of vertices times a bound on the
degrees. -/
theorem two_mul_ncard_labelCut_id_le [Finite V(G)] [Finite E(G)] {Δ : ℕ}
    (hΔ : ∀ x ∈ V(G), G.nonloopIncidenceCount x ≤ Δ) :
    2 * (G.labelCut id).ncard ≤ Δ * V(G).ncard := by
  have := Fintype.ofFinite V(G)
  calc 2 * (G.labelCut id).ncard
      = ∑ x : V(G), G.nonloopIncidenceCount x := by
        simp [← sum_ncard_edgeCut_labelPart, ncard_edgeCut_singleton]
    _ ≤ ∑ _x : V(G), Δ := Finset.sum_le_sum fun x _ ↦ hΔ x x.property
    _ = Δ * V(G).ncard := by simp [mul_comm]

/-! ### Connected labellings -/

/-- A labelling of the vertices of a multigraph is connected when each of its nonempty parts
induces a connected subgraph. -/
def IsConnectedLabeling (G : Graph V E) (p : V(G) → ι) : Prop :=
  ∀ i, (labelPart p i).Nonempty → (G.induce (labelPart p i)).Connected

theorem isConnectedLabeling_iff : G.IsConnectedLabeling p ↔
    ∀ i, (labelPart p i).Nonempty → (G.induce (labelPart p i)).Connected := Iff.rfl

/-- The labelling of the vertices by themselves is connected. -/
theorem isConnectedLabeling_id : G.IsConnectedLabeling (id : V(G) → V(G)) := fun x _ ↦
  connected_of_vertexSet_eq_singleton (x := x.val) (by simp)

/-- Merge the parts of a connected labelling along a map `f` of the labels. If every label `j` with
`f j ≠ j` whose part is nonempty has an edge joining its part to the part of `f j`, and `f` is
idempotent, then the merged labelling is connected. -/
theorem IsConnectedLabeling.comp (hp : G.IsConnectedLabeling p) {f : ι → ι}
    (hf : ∀ i, f (f i) = f i) (h : ∀ i ∈ range p, f i ≠ i →
      (G.edgesBetween (labelPart p i) (labelPart p (f i))).Nonempty) :
    G.IsConnectedLabeling (f ∘ p) := by
  intro a ha
  have hle : ∀ {i}, f i = a → G.induce (labelPart p i) ≤ G.induce (labelPart (f ∘ p) a) :=
    fun {i} hi ↦ by
      have hsub : labelPart p i ⊆ labelPart (f ∘ p) a := by
        rw [labelPart_comp]
        exact subset_biUnion_of_mem (u := labelPart p) hi
      exact ⟨hsub, fun e x y hxy ↦ ⟨hxy.1, hsub hxy.2.1, hsub hxy.2.2⟩⟩
  -- The part of the centre `a` is nonempty: some part merged into it is, and is joined to it.
  obtain ⟨z, hz⟩ : (labelPart p a).Nonempty := by
    obtain ⟨x, rfl⟩ := labelPart_nonempty_iff.mp ha
    by_cases hx : f (p x) = p x
    · exact labelPart_nonempty_iff.mpr ⟨x, hx.symm⟩
    · obtain ⟨e, he⟩ := h (p x) (mem_range_self x) hx
      obtain ⟨-, -, y, hy, -⟩ := mem_edgesBetween.mp he
      exact ⟨y, hy⟩
  have hfa : f a = a := by
    obtain ⟨x, rfl⟩ := labelPart_nonempty_iff.mp ha
    exact hf (p x)
  have hpa := hp a ⟨z, hz⟩
  have key : ∀ x ∈ labelPart (f ∘ p) a, (G.induce (labelPart (f ∘ p) a)).Reachable x z := by
    intro x hx
    obtain ⟨hxG, hxa⟩ := mem_labelPart.mp hx
    set i := p ⟨x, hxG⟩
    have hxi : x ∈ labelPart p i := mem_labelPart.mpr ⟨hxG, rfl⟩
    by_cases hia : f i = i
    · obtain rfl : i = a := hia.symm.trans hxa
      exact (hpa.reachable hxi hz).mono (hle hfa)
    · obtain ⟨e, he⟩ := h i (mem_range_self _) hia
      obtain ⟨u, hu, v, hv, huv⟩ := mem_edgesBetween.mp he
      have hxa' : f i = a := hxa
      rw [hxa'] at hv
      have huv' : (G.induce (labelPart (f ∘ p) a)).IsLink e u v :=
        ⟨huv, (hle hxa').vertexSet_mono hu, (hle hfa).vertexSet_mono hv⟩
      exact (((hp i ⟨x, hxi⟩).reachable hxi hu).mono (hle hxa')).trans
        (huv'.reachable.trans ((hpa.reachable hv hz).mono (hle hfa)))
  exact connected_iff_forall_reachable.mpr
    ⟨ha, fun x y hx hy ↦ (key x hx).trans (key y hy).symm⟩

/-! ### Connected families -/

/-- Any finite set of nonempty parts of a connected labelling is a connected family. -/
theorem IsConnectedLabeling.isConnectedFamily (hp : G.IsConnectedLabeling p)
    {S : Finset (Set V)} (hS : ∀ A ∈ S, ∃ i ∈ range p, labelPart p i = A) :
    G.IsConnectedFamily S where
  pairwiseDisjoint A hA B hB hAB := by
    obtain ⟨i, -, rfl⟩ := hS A hA
    obtain ⟨j, -, rfl⟩ := hS B hB
    exact pairwise_disjoint_labelPart p fun hij ↦ hAB (by rw [hij])
  subset_vertexSet A hA := by
    obtain ⟨i, -, rfl⟩ := hS A hA
    exact labelPart_subset p i
  connected A hA := by
    obtain ⟨i, hi, rfl⟩ := hS A hA
    exact isConnectedLabeling_iff.mp hp i (labelPart_nonempty_iff.mpr hi)

/-- For every connected family, some connected labelling of the vertices by sets of vertices labels
the vertices of each member `A` by `A`. -/
theorem IsConnectedFamily.exists_isConnectedLabeling {S : Finset (Set V)}
    (hS : G.IsConnectedFamily S) : ∃ p : V(G) → Set V, G.IsConnectedLabeling p ∧
      ∀ A ∈ S, ∀ x : V(G), x.val ∈ A → p x = A := by
  classical
  set p : V(G) → Set V := fun x ↦ if hx : ∃ A ∈ S, x.val ∈ A then hx.choose else {x.val} with hpdef
  have hpA : ∀ A ∈ S, ∀ x : V(G), x.val ∈ A → p x = A := fun A hA x hx ↦ by
    have hx' : ∃ A ∈ S, x.val ∈ A := ⟨A, hA, hx⟩
    rw [hpdef]
    simp only [dite_eq_left hx']
    by_contra hne
    exact Set.disjoint_left.mp (hS.pairwiseDisjoint hx'.choose_spec.1 hA hne)
      hx'.choose_spec.2 hx
  have hpx : ∀ x : V(G), (¬ ∃ A ∈ S, x.val ∈ A) → p x = {x.val} := fun x hx ↦ dite_eq_right hx
  have hmem : ∀ x : V(G), x.val ∈ p x := fun x ↦ by
    by_cases hx : ∃ A ∈ S, x.val ∈ A
    · obtain ⟨A, hA, hx⟩ := hx
      exact (hpA A hA x hx).symm ▸ hx
    · simp [hpx x hx]
  refine ⟨p, isConnectedLabeling_iff.mpr fun B hB ↦ ?_, hpA⟩
  obtain ⟨x, rfl⟩ := labelPart_nonempty_iff.mp hB
  by_cases hx : ∃ A ∈ S, x.val ∈ A
  · obtain ⟨A, hA, hx⟩ := hx
    have hpart : labelPart p A = A := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ mem_labelPart.mpr ⟨hS.subset_vertexSet A hA hy, hpA A hA _ hy⟩⟩
      obtain ⟨hyG, hyA⟩ := mem_labelPart.mp hy
      exact hyA ▸ hmem ⟨y, hyG⟩
    rw [hpA A hA x hx, hpart]
    exact hS.connected A hA
  · refine connected_of_vertexSet_eq_singleton (x := x.val) ?_
    ext y
    rw [vertexSet_induce, hpx x hx, mem_labelPart, mem_singleton_iff]
    refine ⟨fun ⟨hyG, hy⟩ ↦ ?_, ?_⟩
    · simpa [hy] using hmem ⟨y, hyG⟩
    · rintro rfl
      exact ⟨x.property, hpx x hx⟩

/-- Let `p` be a labelling of the vertices by sets of vertices which labels the vertices of each
member `A` of a family `S` by `A`. Then every edge of the quotient graph of `S` is an edge of the
quotient of `G` by `p`. -/
theorem image_edgeSet_quotientGraph_subset {S : Finset (Set V)} {p : V(G) → Set V}
    (hp : ∀ A ∈ S, ∀ x : V(G), x.val ∈ A → p x = A) :
    Sym2.map Subtype.val '' (G.quotientGraph S).edgeSet ⊆ (G.toSimpleGraph.map p).edgeSet := by
  refine SimpleGraph.Hom.image_edgeSet_subset
    (G := G.quotientGraph S) (G' := G.toSimpleGraph.map p) ⟨Subtype.val, fun {A B} hAB ↦ ?_⟩
  obtain ⟨hne, x, hx, y, hy, hxy⟩ := quotientGraph_adj.mp hAB
  have hpx := hp A A.property ⟨x, hxy.left_mem⟩ hx
  have hpy := hp B B.property ⟨y, hxy.right_mem⟩ hy
  have hne' : A.val ≠ B.val := Subtype.coe_ne_coe.mpr hne
  refine (SimpleGraph.map_adj' _ _ _ _).mpr
    ⟨hne', ⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, ⟨fun h ↦ hne' ?_, hxy⟩, hpx, hpy⟩
  rw [← hpx, ← hpy, h]

end Graph
