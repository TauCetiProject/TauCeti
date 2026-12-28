/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Labeling
public import TauCeti.Combinatorics.Graph.MinorSparse.Basic

/-!
# Sparse labellings of a multigraph

Let `p : V(G) → ι` be a labelling of the vertices of a multigraph `G`. It is `(c, k)`-sparse when
the edges of the quotient graph `G.toSimpleGraph.map p` inside any finite set `T` of labels number
at most `c (t + k)`, for `t` the number of labels in `T` whose parts are nonempty. Minor-sparsity of
`G` is sparsity of all labellings with connected parts.

## Main definitions

* `Graph.IsSparseLabeling`: the sparsity condition on the quotient graph.

## Main results

* `Graph.IsConnectedFamily.exists_isConnectedLabeling`: the members of a connected family are parts
  of a connected labelling.
* `Graph.isMinorSparse_iff_forall_isSparseLabeling`: a multigraph is minor-sparse if and only if
  its connected labellings are sparse.
* `Graph.isMinorSparse_div`: every multigraph with finitely many edges, up to multiplicity, is
  `(c, k)`-minor-sparse for some `k`, for each `c > 0`.

## References

* openai/math, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, in
  `lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/`: `Map.Sparse` in
  `SeparatorSpec.lean` is an earlier formalization of the sparsity of connected labellings, for
  multigraphs of degree at most 4 and `c = 100`.
-/

public section

open Set

namespace Graph

variable {V E ι : Type*} {G : Graph V E} {p : V(G) → ι} {c k : ℝ}

/-- A labelling is `(c, k)`-sparse when, for every finite set `T` of labels, an edge of `G` joins
the parts of at most `c (t + k)` pairs of distinct labels in `T`, where `t` is the number of labels
in `T` whose parts are nonempty. -/
def IsSparseLabeling (G : Graph V E) (p : V(G) → ι) (c k : ℝ) : Prop :=
  ∀ T : Finset ι, (((G.toSimpleGraph.map p).edgeSet ∩ T.sym2).ncard : ℝ) ≤
    c * (((T : Set ι) ∩ range p).ncard + k)

theorem isSparseLabeling_iff : G.IsSparseLabeling p c k ↔
    ∀ T : Finset ι, (((G.toSimpleGraph.map p).edgeSet ∩ T.sym2).ncard : ℝ) ≤
      c * (((T : Set ι) ∩ range p).ncard + k) := Iff.rfl

/-- The nonempty parts of a connected labelling over a finite set of labels form a connected
family. -/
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

/-- The connected labellings of a `(c, k)`-minor-sparse multigraph are `(c, k)`-sparse. -/
theorem IsMinorSparse.isSparseLabeling (hG : G.IsMinorSparse c k)
    (hp : G.IsConnectedLabeling p) : G.IsSparseLabeling p c k := by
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

/-- A `(0, k)`-sparse labelling cuts no edge. -/
theorem IsSparseLabeling.labelCut_eq_empty (hp : G.IsSparseLabeling p 0 k) :
    G.labelCut p = ∅ := by
  classical
  refine eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨x, y, hxy, hne⟩ := mem_labelCut.mp he
  have hcard : ((G.toSimpleGraph.map p).edgeSet ∩ ({p x, p y} : Finset ι).sym2).ncard = 0 := by
    simpa using isSparseLabeling_iff.mp hp {p x, p y}
  rw [ncard_eq_zero ((Finset.finite_toSet _).subset inter_subset_right)] at hcard
  have hmem : s(p x, p y) ∈ (G.toSimpleGraph.map p).edgeSet := (SimpleGraph.map_adj' _ _ _ _).mpr
    ⟨hne, x, y, hxy.toSimpleGraph_adj fun h ↦ hne (congrArg p (Subtype.ext h)), rfl, rfl⟩
  exact hcard.subset ⟨hmem, by simp⟩

/-- The members of a connected family are parts of a connected labelling by sets of vertices, which
labels the vertices of each member `A` by `A` and every other vertex `x` by `{x}`. -/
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

/-- A multigraph is `(c, k)`-minor-sparse exactly when its connected labellings are
`(c, k)`-sparse. It is enough to consider labellings by sets of vertices. -/
theorem isMinorSparse_iff_forall_isSparseLabeling :
    G.IsMinorSparse c k ↔
      ∀ p : V(G) → Set V, G.IsConnectedLabeling p → G.IsSparseLabeling p c k := by
  refine ⟨fun hG p hp ↦ hG.isSparseLabeling hp, fun h ↦ isMinorSparse_iff.mpr fun S hS ↦ ?_⟩
  obtain ⟨p, hp, hpA⟩ := hS.exists_isConnectedLabeling
  have hrange : (S : Set (Set V)) ∩ range p = S := inter_eq_left.mpr fun A hA ↦ by
    obtain ⟨x, hx⟩ := hS.nonempty hA
    exact ⟨⟨x, hS.subset_vertexSet A hA hx⟩, hpA A hA _ hx⟩
  have hT := isSparseLabeling_iff.mp (h p hp) S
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
  refine isMinorSparse_iff_forall_isSparseLabeling.mpr fun p _ ↦ isSparseLabeling_iff.mpr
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
