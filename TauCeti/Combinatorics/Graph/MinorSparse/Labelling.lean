/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
public import TauCeti.Combinatorics.Graph.MinorSparse.Basic

/-!
# Labelled partitions of a multigraph

A partition of the vertices of a multigraph `G` is recorded as a labelling `p : V(G) → ι`. Its
parts are the fibres `Graph.labelPart p i`, some of which may be empty: this is convenient when
parts are merged, since the labels then stay the same. An edge of `G` either lies inside a part or
joins the parts of two distinct labels. Applying `p` to the two ends of an edge gives an unordered
pair of labels, and the edges cut by the partition, the edges joining two given parts and the edges
leaving a part are all described by this pair.

The quotient of `G` by the labelling is the simple graph `G.toSimpleGraph.map p` on the labels. A
labelling is `(c, k)`-sparse when the edges of this graph inside any set `T` of labels number at
most `c (t + k)`, for `t` the number of labels in `T` whose parts are nonempty. Minor-sparsity of
`G` is sparsity of all labellings with connected parts.

## Main definitions

* `Graph.labelPart`: the vertices with a given label.
* `Graph.edgesBetween`: the edges with one end in each of two vertex sets.
* `Graph.labelCut`: the edges whose ends have different labels.
* `Graph.IsConnectedLabelling`: every nonempty part is connected.
* `Graph.IsSparseLabelling`: the sparsity condition on the quotient graph.

## Main results

* `Graph.IsConnectedFamily.exists_isConnectedLabelling`: the members of a connected family are parts
  of a connected labelling.
* `Graph.isMinorSparse_iff_forall_isSparseLabelling`: a multigraph is minor-sparse if and only if
  its connected labellings are sparse.
* `Graph.isMinorSparse_div`: every multigraph with finitely many edges, up to multiplicity, is
  `(c, k)`-minor-sparse for some `k`, for each `c > 0`.
-/

public section

open Set

namespace Graph

variable {V E ι κ : Type*} {G : Graph V E} {p : V(G) → ι} {i j : ι} {c k : ℝ}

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
    Pairwise (Function.onFun Disjoint (labelPart p)) := fun i j hij ↦
  Set.disjoint_left.mpr fun x hi hj ↦ by
    obtain ⟨_, rfl⟩ := mem_labelPart.mp hi
    exact hij (mem_labelPart.mp hj).2

/-- Relabelling along `f` merges the parts whose labels have the same image. -/
theorem labelPart_comp (f : ι → κ) (p : V(G) → ι) (a : κ) :
    labelPart (f ∘ p) a = ⋃ i ∈ f ⁻¹' {a}, labelPart p i := by
  ext x
  simp

/-- The parts of the labelling of the vertices by themselves are the singletons. -/
@[simp]
theorem labelPart_id (x : V(G)) : labelPart id x = {x.val} := by
  simp [labelPart]

/-! ### Edges and labels -/

/-- The edges of a multigraph with one end in `A` and the other in `B`. -/
def edgesBetween (G : Graph V E) (A B : Set V) : Set E := {e | ∃ x ∈ A, ∃ y ∈ B, G.IsLink e x y}

@[simp]
theorem mem_edgesBetween {A B : Set V} {e : E} :
    e ∈ G.edgesBetween A B ↔ ∃ x ∈ A, ∃ y ∈ B, G.IsLink e x y := Iff.rfl

theorem edgesBetween_comm (G : Graph V E) (A B : Set V) :
    G.edgesBetween A B = G.edgesBetween B A := by
  ext e
  constructor <;> exact fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, hxy.symm⟩

/-- The edges cut by a labelling: those whose ends have different labels. -/
def labelCut (G : Graph V E) (p : V(G) → ι) : Set E :=
  {e | ∃ x y : V(G), G.IsLink e x y ∧ p x ≠ p y}

@[simp]
theorem mem_labelCut {e : E} : e ∈ G.labelCut p ↔ ∃ x y : V(G), G.IsLink e x y ∧ p x ≠ p y :=
  Iff.rfl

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

/-- The edges of the quotient graph are the pairs of distinct labels carried by the ends of an
edge. -/
theorem mem_edgeSet_map_toSimpleGraph {z : Sym2 ι} : z ∈ (G.toSimpleGraph.map p).edgeSet ↔
    ¬ z.IsDiag ∧ ∃ e : E(G), (G.edgeEnds e).map p = z := by
  induction z with
  | mk i j =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj', Sym2.mk_isDiag_iff]
    refine and_congr_right fun hij ↦ ⟨?_, ?_⟩
    · rintro ⟨x, y, ⟨-, e, he⟩, rfl, rfl⟩
      exact ⟨⟨e, he.edge_mem⟩, by rw [(G.edgeEnds_eq_iff_isLink _ x y).mpr he, Sym2.map_mk]⟩
    · rintro ⟨e, he⟩
      have hmem : e.val ∈ G.edgesBetween (labelPart p i) (labelPart p j) := by
        rw [edgesBetween_labelPart]
        exact ⟨e, he, rfl⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hmem
      obtain ⟨hxG, rfl⟩ := mem_labelPart.mp hx
      obtain ⟨hyG, rfl⟩ := mem_labelPart.mp hy
      exact ⟨⟨x, hxG⟩, ⟨y, hyG⟩, hxy.toSimpleGraph_adj fun h ↦ hij (by subst h; rfl), rfl, rfl⟩

/-! ### Connected labellings -/

/-- A labelling of the vertices of a multigraph is connected when each of its nonempty parts
induces a connected subgraph. -/
def IsConnectedLabelling (G : Graph V E) (p : V(G) → ι) : Prop :=
  ∀ i, (labelPart p i).Nonempty → (G.induce (labelPart p i)).Connected

theorem isConnectedLabelling_iff : G.IsConnectedLabelling p ↔
    ∀ i, (labelPart p i).Nonempty → (G.induce (labelPart p i)).Connected := Iff.rfl

/-- The labelling of the vertices by themselves is connected. -/
theorem isConnectedLabelling_id : G.IsConnectedLabelling (id : V(G) → V(G)) := fun x _ ↦
  connected_of_vertexSet_eq_singleton (x := x.val) (by simp)

/-- Merge the parts of a connected labelling along a map `f` of the labels. If every label `j` with
`f j ≠ j` whose part is nonempty has an edge joining its part to the part of `f j`, and `f` is
idempotent, then the merged labelling is connected. -/
theorem IsConnectedLabelling.comp (hp : G.IsConnectedLabelling p) {f : ι → ι}
    (hf : ∀ i, f (f i) = f i) (h : ∀ i ∈ range p, f i ≠ i →
      (G.edgesBetween (labelPart p i) (labelPart p (f i))).Nonempty) :
    G.IsConnectedLabelling (f ∘ p) := by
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
    · obtain ⟨e, -, -, y, hy, -⟩ := h (p x) (mem_range_self x) hx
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
    · obtain ⟨e, u, hu, v, hv, huv⟩ := h i (mem_range_self _) hia
      have hxa' : f i = a := hxa
      rw [hxa'] at hv
      have huv' : (G.induce (labelPart (f ∘ p) a)).IsLink e u v :=
        ⟨huv, (hle hxa').vertexSet_mono hu, (hle hfa).vertexSet_mono hv⟩
      exact (((hp i ⟨x, hxi⟩).reachable hxi hu).mono (hle hxa')).trans
        (huv'.reachable.trans ((hpa.reachable hv hz).mono (hle hfa)))
  exact connected_iff_forall_reachable.mpr
    ⟨ha, fun x y hx hy ↦ (key x hx).trans (key y hy).symm⟩

/-! ### Sparse labellings -/

/-- A labelling is `(c, k)`-sparse when, for every finite set `T` of labels, an edge of `G` joins
the parts of at most `c (t + k)` pairs of distinct labels in `T`, where `t` is the number of labels
in `T` whose parts are nonempty. -/
def IsSparseLabelling (G : Graph V E) (p : V(G) → ι) (c k : ℝ) : Prop :=
  ∀ T : Finset ι, (((G.toSimpleGraph.map p).edgeSet ∩ T.sym2).ncard : ℝ) ≤
    c * (((T : Set ι) ∩ range p).ncard + k)

theorem isSparseLabelling_iff : G.IsSparseLabelling p c k ↔
    ∀ T : Finset ι, (((G.toSimpleGraph.map p).edgeSet ∩ T.sym2).ncard : ℝ) ≤
      c * (((T : Set ι) ∩ range p).ncard + k) := Iff.rfl

/-- The nonempty parts of a connected labelling over a finite set of labels form a connected
family. -/
theorem IsConnectedLabelling.isConnectedFamily (hp : G.IsConnectedLabelling p)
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
    exact hp i (labelPart_nonempty_iff.mpr hi)

/-- The connected labellings of a `(c, k)`-minor-sparse multigraph are `(c, k)`-sparse. -/
theorem IsMinorSparse.isSparseLabelling (hG : G.IsMinorSparse c k)
    (hp : G.IsConnectedLabelling p) : G.IsSparseLabelling p c k := by
  classical
  intro T
  set T' : Finset ι := {i ∈ T | i ∈ range p}
  have hinj : InjOn (labelPart p) T' := by
    intro i hi j _ hij
    by_contra hne
    have hd := pairwise_disjoint_labelPart p hne
    rw [Function.onFun, ← hij, disjoint_self] at hd
    exact (labelPart_nonempty_iff.mpr (Finset.mem_filter.mp hi).2).ne_empty hd
  have hS : G.IsConnectedFamily (T'.image (labelPart p)) := hp.isConnectedFamily fun A hA ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  have hcard : ((T : Set ι) ∩ range p).ncard = (T'.image (labelPart p)).card := by
    rw [Finset.card_image_of_injOn hinj, ← ncard_coe_finset]
    congr 1
    ext i
    simp [T']
  rw [hcard]
  refine le_trans ?_ (isMinorSparse_iff.mp hG _ hS)
  -- Read each member of the family as its label.
  choose r hr using fun A : (T'.image (labelPart p) : Finset (Set V)) ↦
    Finset.mem_image.mp A.property
  have hrA : ∀ i (hi : i ∈ T'), r ⟨labelPart p i, Finset.mem_image_of_mem _ hi⟩ = i := fun i hi ↦
    hinj (hr _).1 hi (hr _).2
  have hsub : (G.toSimpleGraph.map p).edgeSet ∩ T.sym2 ⊆
      Sym2.map r '' (G.quotientGraph (T'.image (labelPart p))).edgeSet := by
    intro z hz
    induction z with
    | mk i j =>
      obtain ⟨hij, hT⟩ := hz
      obtain ⟨hne, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hij
      obtain ⟨hxT, hyT⟩ := Finset.mk_mem_sym2_iff.mp hT
      have hx' : p x ∈ T' := Finset.mem_filter.mpr ⟨hxT, mem_range_self x⟩
      have hy' : p y ∈ T' := Finset.mem_filter.mpr ⟨hyT, mem_range_self y⟩
      refine ⟨s(⟨_, Finset.mem_image_of_mem _ hx'⟩, ⟨_, Finset.mem_image_of_mem _ hy'⟩), ?_, ?_⟩
      · refine quotientGraph_adj.mpr ⟨fun h ↦ hne (hinj hx' hy' (congrArg Subtype.val h)), ?_⟩
        exact ⟨x, mem_labelPart.mpr ⟨x.property, rfl⟩, y, mem_labelPart.mpr ⟨y.property, rfl⟩,
          hxy.2⟩
      · rw [Sym2.map_mk, hrA _ hx', hrA _ hy']
  exact mod_cast (ncard_le_ncard hsub (toFinite _)).trans (ncard_image_le (toFinite _))

/-- The members of a connected family are parts of a connected labelling by sets of vertices, which
labels the vertices of each member `A` by `A` and every other vertex `x` by `{x}`. -/
theorem IsConnectedFamily.exists_isConnectedLabelling {S : Finset (Set V)}
    (hS : G.IsConnectedFamily S) : ∃ p : V(G) → Set V, G.IsConnectedLabelling p ∧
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
  refine ⟨p, fun B hB ↦ ?_, hpA⟩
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

/-- A multigraph is `(c, k)`-minor-sparse exactly when its connected labellings are
`(c, k)`-sparse. It is enough to consider labellings by sets of vertices. -/
theorem isMinorSparse_iff_forall_isSparseLabelling :
    G.IsMinorSparse c k ↔
      ∀ p : V(G) → Set V, G.IsConnectedLabelling p → G.IsSparseLabelling p c k := by
  refine ⟨fun hG p hp ↦ hG.isSparseLabelling hp, fun h ↦ isMinorSparse_iff.mpr fun S hS ↦ ?_⟩
  obtain ⟨p, hp, hpA⟩ := hS.exists_isConnectedLabelling
  have hrange : (S : Set (Set V)) ∩ range p = S := inter_eq_left.mpr fun A hA ↦ by
    obtain ⟨x, hx⟩ := hS.nonempty hA
    exact ⟨⟨x, hS.subset_vertexSet A hA hx⟩, hpA A hA _ hx⟩
  have hT := isSparseLabelling_iff.mp (h p hp) S
  rw [hrange, ncard_coe_finset] at hT
  refine le_trans (mod_cast ?_) hT
  rw [← ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine ncard_le_ncard ?_ ((Finset.finite_toSet _).subset inter_subset_right)
  rintro _ ⟨z, hz, rfl⟩
  induction z with
  | mk A B =>
    obtain ⟨hne, x, hx, y, hy, hxy⟩ := quotientGraph_adj.mp hz
    have hpx := hpA A A.property ⟨x, hxy.left_mem⟩ hx
    have hpy := hpA B B.property ⟨y, hxy.right_mem⟩ hy
    have hne' : A.val ≠ B.val := fun h ↦ hne (Subtype.ext h)
    refine ⟨?_, by simp [Sym2.map_mk]⟩
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj']
    refine ⟨hne', ⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, ⟨fun h ↦ hne' ?_, hxy⟩, hpx, hpy⟩
    rw [← hpx, ← hpy, h]

/-- For every `c > 0`, a multigraph with `m` edges after simplification is
`(c, m / c)`-minor-sparse. -/
theorem isMinorSparse_div [Finite G.toSimpleGraph.edgeSet] (hc : 0 < c) :
    G.IsMinorSparse c (G.toSimpleGraph.edgeSet.ncard / c) := by
  refine isMinorSparse_iff_forall_isSparseLabelling.mpr fun p _ ↦ isSparseLabelling_iff.mpr
    fun T ↦ ?_
  have hsub : (G.toSimpleGraph.map p).edgeSet ∩ T.sym2 ⊆
      Sym2.map p '' G.toSimpleGraph.edgeSet := fun z hz ↦ by
    induction z with
    | mk i j =>
      obtain ⟨-, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hz.1
      exact ⟨s(x, y), hxy, rfl⟩
  rw [mul_add, mul_div_cancel₀ _ hc.ne']
  refine le_add_of_nonneg_of_le (mul_nonneg hc.le (Nat.cast_nonneg _)) (mod_cast ?_)
  exact (ncard_le_ncard hsub ((toFinite _).image _)).trans (ncard_image_le (toFinite _))

end Graph
