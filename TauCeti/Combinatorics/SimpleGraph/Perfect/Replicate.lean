/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# The replication lemma

Replicating a vertex `x` of a graph `G` adds a new vertex `x'` that is joined to `x` and to
every neighbour of `x`. We realise this as the graph `SimpleGraph.replicate G x` on `Option V`:
the old vertices `some v` keep their adjacencies, and the new vertex is `none`.

Lovász's replication lemma (`SimpleGraph.IsPerfect.replicate`) says that replicating a vertex of a
perfect graph gives a perfect graph. It is the step from which Lovász derived the perfect graph
theorem, that the complement of a perfect graph is perfect.

The proof follows Diestel. A finite induced subgraph of `G.replicate x` either misses one of `x`
and `x'`, and is then a copy of an induced subgraph of `G`, or contains both, and is then
obtained by replicating `x` in a finite induced subgraph of `G`. So it suffices to colour the
replication `G'` of a vertex `x` of a finite perfect graph `G` with `ω(G')` colours.

* If `x` lies in a maximum clique of `G`, adding `x'` to that clique shows `ω(G') = ω(G) + 1`,
  and `x'` takes a new colour in a colouring of `G` with `ω(G)` colours.
* Otherwise fix a colouring of `G` with `ω(G)` colours, and let `D` be the set of vertices other
  than `x` with the colour of `x`. Every maximum clique of `G` meets every colour class, but avoids
  `x`, so it meets `D`; hence `G - D` has clique number less than `ω(G)` and, being perfect, can
  be coloured with `ω(G) - 1` colours. The set `D ∪ {x'}` is independent in `G'`, and takes one
  further colour.

## Main definitions

* `SimpleGraph.replicate G x`: the graph obtained from `G` by replicating the vertex `x`.

## Main results

* `SimpleGraph.IsPerfect.replicate`: replicating a vertex of a perfect graph gives a perfect
  graph.
* `SimpleGraph.Embedding.replicate`: an embedding of graphs extends to an embedding of the graphs
  obtained by replicating a vertex and its image.

## References

* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. **2** (1972),
  253–267.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, Section 5.5,
  Lemma 5.5.5.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The graph obtained from `G` by replicating the vertex `x`: on `Option V`, the old vertices
`some v` keep their adjacencies, and the new vertex `none` is joined to `some x` and to `some w`
for every neighbour `w` of `x`. -/
def replicate (G : SimpleGraph V) (x : V) : SimpleGraph (Option V) :=
  fromRel fun a b ↦
    match a, b with
    | some u, some v => G.Adj u v
    | none, some v => v = x ∨ G.Adj x v
    | _, _ => False

variable {x : V}

@[simp]
theorem replicate_adj_some_some {u v : V} :
    (G.replicate x).Adj (some u) (some v) ↔ G.Adj u v := by
  simp only [replicate, fromRel_adj, ne_eq, Option.some.injEq, G.adj_comm v u, or_self]
  exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩

@[simp]
theorem replicate_adj_none_some {v : V} :
    (G.replicate x).Adj none (some v) ↔ v = x ∨ G.Adj x v := by
  simp [replicate, fromRel_adj]

@[simp]
theorem replicate_adj_some_none {v : V} :
    (G.replicate x).Adj (some v) none ↔ v = x ∨ G.Adj x v := by
  rw [adj_comm, replicate_adj_none_some]

/-- The old vertices of `G.replicate x` span a copy of `G`. -/
def Embedding.replicateSome (G : SimpleGraph V) (x : V) : G ↪g G.replicate x where
  toFun := some
  inj' := Option.some_injective V
  map_rel_iff' := replicate_adj_some_some

@[simp]
theorem Embedding.replicateSome_apply (v : V) : Embedding.replicateSome G x v = some v :=
  (rfl)

/-- An embedding `f` of graphs extends to an embedding of the graphs obtained by replicating a
vertex `y` and its image `f y`, sending the new vertex to the new vertex. -/
def Embedding.replicate (f : H ↪g G) (y : W) : H.replicate y ↪g G.replicate (f y) where
  toFun := Option.map f
  inj' := Option.map_injective f.injective
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp [f.injective.eq_iff]

@[simp]
theorem Embedding.replicate_apply (f : H ↪g G) (y : W) (a : Option W) :
    Embedding.replicate f y a = a.map f :=
  (rfl)

/-- The image of the embedding `Embedding.replicate f y` consists of the new vertex and the old
vertices in the image of `f`. -/
theorem Embedding.range_replicate (f : H ↪g G) (y : W) :
    Set.range (Embedding.replicate f y) = insert none (some '' Set.range f) := by
  ext a
  cases a <;> simp [eq_comm]

/-- If `x` lies in a maximum clique of a finite perfect graph `G`, then `G.replicate x` can be
coloured with as many colours as its clique number. -/
private theorem IsPerfect.colorable_cliqueNum_replicate_of_mem [Finite V] (hG : G.IsPerfect)
    {s : Finset V} (hs : G.IsNClique G.cliqueNum s) (hx : x ∈ s) :
    (G.replicate x).Colorable (G.replicate x).cliqueNum := by
  classical
  -- the clique `s` together with the new vertex is a clique with one more vertex
  have hω : G.cliqueNum + 1 ≤ (G.replicate x).cliqueNum := by
    let e := (Embedding.replicateSome G x).toEmbedding
    have hc : (G.replicate x).IsClique ((insert none (s.map e) : Finset _) : Set (Option V)) := by
      rw [Finset.coe_insert, Finset.coe_map, isClique_insert]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
        simpa [e] using hs.isClique hu hv (ne_of_apply_ne _ huv)
      · rintro _ ⟨v, hv, rfl⟩ -
        simp only [e, RelEmbedding.coe_toEmbedding, Embedding.replicateSome_apply,
          replicate_adj_none_some]
        by_cases hvx : v = x
        · exact .inl hvx
        · exact .inr (hs.isClique hx hv (Ne.symm hvx))
    have := hc.card_le_cliqueNum
    rwa [Finset.card_insert_of_notMem (by simp [e]), Finset.card_map, hs.card_eq] at this
  -- a colouring of `G` with `ω(G)` colours extends by a new colour for the new vertex
  obtain ⟨c⟩ := hG.colorable_cliqueNum
  let c' : (G.replicate x).Coloring (Option (Fin G.cliqueNum)) :=
    Coloring.mk (Option.map c) fun {a b} hab ↦ by
      cases a <;> cases b <;> simp_all [c.valid]
  exact c'.colorable.mono (by simpa using hω)

/-- If `x` lies in no maximum clique of a finite perfect graph `G`, then `G.replicate x` can be
coloured with as many colours as its clique number. -/
private theorem IsPerfect.colorable_cliqueNum_replicate_of_notMem [Finite V] (hG : G.IsPerfect)
    (hx : ∀ s : Finset V, G.IsNClique G.cliqueNum s → x ∉ s) :
    (G.replicate x).Colorable (G.replicate x).cliqueNum := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c⟩ := hG.colorable_cliqueNum
  -- the vertices other than `x` with the colour of `x`
  let D : Set V := {v | c v = c x ∧ v ≠ x}
  -- a maximum clique contains a vertex of each colour; avoiding `x`, it meets `D`
  have hfree : (G.induce Dᶜ).CliqueFree G.cliqueNum := by
    intro t ht
    have ht' := ht.map_copy (Embedding.induce Dᶜ).toCopy
    obtain ⟨v, hv, hcv⟩ := c.surjOn_of_card_le_isClique ht'.isClique
      (by rw [ht'.card_eq, Fintype.card_fin]) (Set.mem_univ (c x))
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
    -- the copy of `G.induce Dᶜ` in `G` sends `w` to `↑w`
    have hw : (Embedding.induce (G := G) Dᶜ).toCopy.toEmbedding w = w := by
      simp only [Copy.toEmbedding, Function.Embedding.coeFn_mk, Copy.coe_mk, Embedding.coe_toHom,
        Embedding.comap_apply, Function.Embedding.subtype_apply]
    rw [hw] at hcv hv
    have hwx : (w : V) = x := by_contra fun h ↦ w.property ⟨hcv, h⟩
    exact hx _ ht' (Finset.mem_coe.1 (hwx ▸ hv))
  have : Nonempty V := ⟨x⟩
  have hω : G.cliqueNum ≠ 0 := G.cliqueNum_ne_zero_of_finite
  -- colour `G - D` with `ω(G) - 1` colours, and `D` and the new vertex with one more colour
  have hd : (G.induce Dᶜ).cliqueNum ≤ G.cliqueNum - 1 := Nat.le_sub_one_of_lt hfree.cliqueNum_lt
  obtain ⟨d⟩ := (hG.induce Dᶜ).colorable_cliqueNum.mono hd
  let f : V → Option (Fin (G.cliqueNum - 1)) := fun v ↦ if h : v ∈ D then none else some (d ⟨v, h⟩)
  have hnone {v : V} (hv : (G.replicate x).Adj none (some v)) : none ≠ f v := by
    simp only [f]
    split_ifs with h
    · exact fun _ ↦ (replicate_adj_none_some.1 hv).elim h.2 fun hxv ↦ c.valid hxv h.1.symm
    · exact (Option.some_ne_none _).symm
  let c' : (G.replicate x).Coloring (Option (Fin (G.cliqueNum - 1))) :=
    Coloring.mk (fun a ↦ a.bind f) fun {a b} hab ↦ by
      cases a with
      | none => cases b with
        | none => exact absurd hab (G.replicate x).irrefl
        | some v => exact hnone hab
      | some u => cases b with
        | none => exact (hnone hab.symm).symm
        | some v =>
          rw [replicate_adj_some_some] at hab
          simp only [Option.bind_some, f]
          split_ifs with hu hv hv
          · exact absurd (hu.1.trans hv.1.symm) (c.valid hab)
          · exact (Option.some_ne_none _).symm
          · exact Option.some_ne_none _
          · exact fun h ↦ d.valid (by simpa using hab) (Option.some.inj h)
  exact c'.colorable.mono (by
    rw [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hω)]
    exact (Embedding.replicateSome G x).toCopy.cliqueNum_le)

/-- Replicating a vertex of a finite perfect graph gives a graph that can be coloured with as many
colours as its clique number. -/
private theorem IsPerfect.colorable_cliqueNum_replicate [Finite V] (hG : G.IsPerfect) (x : V) :
    (G.replicate x).Colorable (G.replicate x).cliqueNum := by
  by_cases h : ∃ s : Finset V, G.IsNClique G.cliqueNum s ∧ x ∈ s
  · obtain ⟨s, hs, hx⟩ := h
    exact hG.colorable_cliqueNum_replicate_of_mem hs hx
  · push Not at h
    exact hG.colorable_cliqueNum_replicate_of_notMem h

/-- Away from the pair formed by `x` and the new vertex, adjacency in `G.replicate x` is adjacency
in `G` after sending the new vertex to `x`. -/
private theorem replicate_adj_iff_adj_getD {a b : Option V} (ha : a = none → b ≠ some x)
    (hb : b = none → a ≠ some x) : (G.replicate x).Adj a b ↔ G.Adj (a.getD x) (b.getD x) := by
  cases a <;> cases b <;> simp_all [adj_comm]

/-- A set of vertices of `G.replicate x` that does not contain both `x` and the new vertex spans a
copy of a subgraph of `G` induced on a set of vertices, through the map sending the new vertex to
`x`. -/
private def induceEmbeddingGetD {s : Set (Option V)} (h : ¬(none ∈ s ∧ some x ∈ s)) :
    (G.replicate x).induce s ↪g G where
  toFun a := a.val.getD x
  inj' := by
    rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hab
    · rfl
    · -- the new vertex and `some b` both go to `x = b`, so `s` contains the new vertex and `x`
      obtain rfl : x = b := hab
      exact (h ⟨ha, hb⟩).elim
    · obtain rfl : a = x := hab
      exact (h ⟨hb, ha⟩).elim
    · obtain rfl : a = b := hab
      rfl
  map_rel_iff' {a b} :=
    (replicate_adj_iff_adj_getD (fun ha hb ↦ h ⟨ha ▸ a.property, hb ▸ b.property⟩)
      fun hb ha ↦ h ⟨hb ▸ b.property, ha ▸ a.property⟩).symm

/-- *Lovász's replication lemma*: replicating a vertex of a perfect graph gives a perfect graph. -/
theorem IsPerfect.replicate (hG : G.IsPerfect) (x : V) : (G.replicate x).IsPerfect := by
  refine isPerfect_iff_forall_colorable.2 fun s ↦ ?_
  by_cases h : none ∈ s ∧ some x ∈ s
  · -- `s` is the image of the replication of `x` in the subgraph induced on the old vertices of `s`
    let t : Set V := some ⁻¹' s
    have : Finite t := (s.finite_toSet.preimage (Option.some_injective V).injOn).to_subtype
    let f := Embedding.replicate (Embedding.induce (G := G) t) ⟨x, h.2⟩
    have hrange : Set.range f = s := by
      rw [Embedding.range_replicate]
      ext a
      cases a with
      | none => simpa using h.1
      | some v => simp [t]
    have hfx : Embedding.induce (G := G) t ⟨x, h.2⟩ = x := Embedding.comap_apply ..
    let e := f.isoInduceRange
    have key := (hG.induce t).colorable_cliqueNum_replicate ⟨x, h.2⟩
    rw [cliqueNum_congr e] at key
    have key' := key.of_hom e.symm.toHom
    rw [hrange] at key'
    rwa [hfx] at key'
  · -- otherwise `s` spans a copy of an induced subgraph of `G`
    exact (hG.of_isIndContained (induceEmbeddingGetD h).isIndContained).colorable_cliqueNum

end SimpleGraph
