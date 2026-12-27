/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Edge-colourings of simple graphs

An edge-colouring of a simple graph is a vertex colouring of its line graph. This module gives
that construction its standard names, so Mathlib's vertex-colouring API applies directly to
edge-colourings.

The `EdgeColoring`, `EdgeColorableWith`, `EdgeColorable`, and `chromaticIndex` interface is adapted
from [Mathlib pull request #33313](https://github.com/leanprover-community/mathlib4/pull/33313) by
Snir Broshi.

It also records the colours present and missing at a vertex in an edge-colouring
(`EdgeColoring.incidentColors`, `EdgeColoring.missingColors`): with more colours than the degree
of `v`, some colour is missing at `v` (`EdgeColoring.missingColors_nonempty_of_degree_lt`), and at
most one edge at `v` has a given colour
(`EdgeColoring.subsingleton_neighborSet_colorClassSubgraph`). This part is
adapted from the Vizing's-theorem stack of Mathlib pull requests
[#43128](https://github.com/leanprover-community/mathlib4/pull/43128) and
[#43130](https://github.com/leanprover-community/mathlib4/pull/43130) by Yiyang He and
Daniel Raggi.

An edge-colouring by `Option C` records a partial edge-colouring by `C`, with `none` marking the
uncoloured edges: if it never uses `none` it gives an edge-colouring by `C`
(`EdgeColoring.edgeColorableWith_of_forall_ne_none`), and a vertex with fewer neighbours than
colours misses some colour of `C` (`EdgeColoring.exists_some_mem_missingColors`).
-/

public section

universe u v w x

namespace SimpleGraph

variable {V : Type u} {W : Type v} {G H : SimpleGraph V} {G' : SimpleGraph W}
  {C : Type w} {D : Type x} {k m : ℕ}

/-- A proper edge-colouring of a simple graph is a colouring of its line graph. -/
abbrev EdgeColoring (G : SimpleGraph V) (C : Type w) : Type (max u w) :=
  G.lineGraph.Coloring C

variable (G) in
/-- The edges at a vertex `v` are pairwise adjacent in the line graph. -/
theorem pairwise_lineGraph_adj_neighborSet (v : V) :
    Pairwise fun w₁ w₂ : G.neighborSet v ↦
      G.lineGraph.Adj ⟨s(v, w₁), w₁.property⟩ ⟨s(v, w₂), w₂.property⟩ := fun _ _ hne ↦
  lineGraph_adj_iff_exists.2
    ⟨fun h ↦ hne (Subtype.ext (Sym2.congr_right.1 (congrArg Subtype.val h))), v,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

namespace EdgeColoring

/-- Construct a proper edge-colouring from a colour function on the edges in which distinct edges
with a common endpoint receive different colours. -/
def mk (c : G.edgeSet → C)
    (valid : ∀ ⦃e f : G.edgeSet⦄ ⦃x : V⦄, e ≠ f → x ∈ (e : Sym2 V) →
      x ∈ (f : Sym2 V) → c e ≠ c f) :
    G.EdgeColoring C :=
  SimpleGraph.Coloring.mk c fun h ↦
    let ⟨hef, _x, he, hf⟩ := lineGraph_adj_iff_exists.1 h
    valid hef he hf

/-- A proper edge-colouring built by `SimpleGraph.EdgeColoring.mk` is its colour function. -/
@[simp]
theorem coe_mk (c : G.edgeSet → C)
    (valid : ∀ ⦃e f : G.edgeSet⦄ ⦃x : V⦄, e ≠ f → x ∈ (e : Sym2 V) →
      x ∈ (f : Sym2 V) → c e ≠ c f) :
    ⇑(mk c valid) = c :=
  (rfl)

/-- Distinct edges with a common endpoint receive different colours. -/
theorem ne_of_mem (c : G.EdgeColoring C) {e f : G.edgeSet} (hef : e ≠ f) {x : V}
    (he : x ∈ (e : Sym2 V)) (hf : x ∈ (f : Sym2 V)) : c e ≠ c f :=
  c.valid (lineGraph_adj_iff_exists.2 ⟨hef, x, he, hf⟩)

/-- In a proper edge-colouring, the edges at a vertex `v` receive pairwise distinct colours. -/
theorem injective_neighborSet (c : G.EdgeColoring C) (v : V) :
    Function.Injective fun w : G.neighborSet v ↦ c ⟨s(v, w), w.property⟩ :=
  c.injective_comp_of_pairwise_adj _ (G.pairwise_lineGraph_adj_neighborSet v)

/-- The spanning subgraph of the edges of colour `i` in an edge-colouring `c`. -/
def colorClassSubgraph (c : G.EdgeColoring C) (i : C) : G.Subgraph where
  verts := Set.univ
  Adj u w := ∃ h : G.Adj u w, c ⟨s(u, w), h⟩ = i
  adj_sub := fun ⟨h, _⟩ ↦ h
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun u w ⟨h, hc⟩ ↦ ⟨h.symm, by
    -- `s(w, u)` and `s(u, w)` are the same edge, but the membership proof in the subtype depends
    -- on the pair, so `rw [Sym2.eq_swap]` cannot rewrite it; equate the two subtype elements.
    rwa [show (⟨s(w, u), h.symm⟩ : G.edgeSet) = ⟨s(u, w), h⟩ from
      Subtype.ext Sym2.eq_swap]⟩⟩

@[simp]
theorem colorClassSubgraph_verts (c : G.EdgeColoring C) (i : C) :
    (c.colorClassSubgraph i).verts = Set.univ :=
  (rfl)

@[simp]
theorem colorClassSubgraph_adj (c : G.EdgeColoring C) (i : C) {u w : V} :
    (c.colorClassSubgraph i).Adj u w ↔ ∃ h : G.Adj u w, c ⟨s(u, w), h⟩ = i :=
  (Iff.rfl)

/-- An edge lies in the colour class of `i` exactly when it is an edge of `G` of colour `i`. -/
@[simp]
theorem mem_edgeSet_colorClassSubgraph (c : G.EdgeColoring C) (i : C) {e : Sym2 V} :
    e ∈ (c.colorClassSubgraph i).edgeSet ↔ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = i := by
  induction e using Sym2.ind with
  | _ u w => exact Iff.rfl

/-- Pull a proper edge-colouring back along a copy of a graph. -/
def ofCopy (f : Copy G G') (c : G'.EdgeColoring C) : G.EdgeColoring C :=
  c.comp f.lineGraph.toHom

/-- Pulling back a proper edge-colouring along a copy applies it to the copied edge. -/
@[simp]
theorem ofCopy_apply (f : Copy G G') (c : G'.EdgeColoring C) (e : G.edgeSet) :
    c.ofCopy f e = c (f.lineGraph.toHom e) :=
  (rfl)

/-- Restrict a proper edge-colouring to a subgraph. -/
def ofLE (h : G ≤ H) (c : H.EdgeColoring C) : G.EdgeColoring C :=
  c.ofCopy (Copy.ofLE G H h)

/-- Restricting a proper edge-colouring keeps the colour of each edge. -/
@[simp]
theorem ofLE_apply (h : G ≤ H) (c : H.EdgeColoring C) (e : G.edgeSet) :
    c.ofLE h e = c ⟨e, edgeSet_mono h e.property⟩ := by
  simp [ofLE, Copy.lineGraph, Copy.toLineGraphEmbedding]

/-! ### Colours at a vertex -/

/-- The colours of the edges at `v`. -/
def incidentColors (c : G.EdgeColoring C) (v : V) : Set C :=
  {a | ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c e = a}

/-- A colour occurs at `v` when some edge at `v` has it. -/
theorem mem_incidentColors {c : G.EdgeColoring C} {v : V} {a : C} :
    a ∈ incidentColors c v ↔ ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c e = a :=
  Iff.rfl

/-- The colours missing at `v`: the colours of no edge at `v`. -/
def missingColors (c : G.EdgeColoring C) (v : V) : Set C :=
  (incidentColors c v)ᶜ

/-- A colour is missing at `v` when no edge at `v` has it. -/
theorem mem_missingColors {c : G.EdgeColoring C} {v : V} {a : C} :
    a ∈ missingColors c v ↔ ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → c e ≠ a := by
  simp only [missingColors, incidentColors, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists,
    not_and, ne_eq]

/-- The colours at `v` are the colours of the edges `s(v, w)` for the neighbours `w` of `v`. -/
theorem incidentColors_eq_range (c : G.EdgeColoring C) (v : V) :
    incidentColors c v = Set.range fun w : G.neighborSet v ↦ c ⟨s(v, w), w.property⟩ := by
  ext a
  constructor
  · rintro ⟨⟨e, he⟩, hv, rfl⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact ⟨⟨w, he⟩, rfl⟩
  · rintro ⟨⟨w, hw⟩, rfl⟩
    exact ⟨⟨s(v, w), hw⟩, Sym2.mem_mk_left v w, rfl⟩

/-- Exactly `G.degree v` colours occur at `v`. -/
theorem ncard_incidentColors_eq_degree (c : G.EdgeColoring C) (v : V)
    [Fintype (G.neighborSet v)] : (incidentColors c v).ncard = G.degree v := by
  rw [incidentColors_eq_range, Set.ncard_range_of_injective (c.injective_neighborSet v),
    Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- With more colours than the degree of `v`, some colour is missing at `v`. -/
theorem missingColors_nonempty_of_degree_lt [Fintype C] (c : G.EdgeColoring C) (v : V)
    [Fintype (G.neighborSet v)] (h : G.degree v < Fintype.card C) :
    (missingColors c v).Nonempty := by
  rw [missingColors, Set.nonempty_compl]
  intro huniv
  have heq := ncard_incidentColors_eq_degree c v
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at heq
  omega

/-- At most one edge at `v` has a given colour: `v` has at most one neighbour in each colour
class. -/
theorem subsingleton_neighborSet_colorClassSubgraph (c : G.EdgeColoring C) (v : V) (a : C) :
    ((c.colorClassSubgraph a).neighborSet v).Subsingleton :=
  fun w₁ ⟨h₁, hc₁⟩ w₂ ⟨h₂, hc₂⟩ ↦ congrArg Subtype.val
    (c.injective_neighborSet v (a₁ := ⟨w₁, h₁⟩) (a₂ := ⟨w₂, h₂⟩) (hc₁.trans hc₂.symm))

/-- Equal ends give equal colours, whatever the proofs of adjacency. -/
theorem apply_mk_congr (c : G.EdgeColoring C) {x z z' : V} (h : z = z')
    (hz : G.Adj x z) (hz' : G.Adj x z') : c ⟨s(x, z), hz⟩ = c ⟨s(x, z'), hz'⟩ := by
  subst h
  rfl

/-- Two edges at `x` of the same colour are equal. -/
theorem eq_of_apply_mk_eq (c : G.EdgeColoring C) {x z z' : V} (hz : G.Adj x z)
    (hz' : G.Adj x z') (h : c ⟨s(x, z), hz⟩ = c ⟨s(x, z'), hz'⟩) : z = z' :=
  congrArg Subtype.val (c.injective_neighborSet x (a₁ := ⟨z, hz⟩) (a₂ := ⟨z', hz'⟩) h)

/-! ### Missing colours on another colouring -/

/-- A colour missing at `x` for `c` is missing at `x` for `c'` when every edge at `x` that `c'`
gives this colour is matched by an edge at `x` that `c` gives this colour. -/
theorem mem_missingColors_of_forall {c : G.EdgeColoring C} {c' : H.EdgeColoring C} {x : V}
    {d : C} (h : ∀ e : H.edgeSet, x ∈ (e : Sym2 V) → c' e = d →
      ∃ f : G.edgeSet, x ∈ (f : Sym2 V) ∧ c f = d)
    (hd : d ∈ missingColors c x) : d ∈ missingColors c' x :=
  mem_missingColors.2 fun e hx he ↦
    let ⟨f, hf, hfd⟩ := h e hx he
    mem_missingColors.1 hd f hf hfd

/-- A colour missing at a vertex stays missing on a subgraph. -/
theorem mem_missingColors_ofLE (hGH : G ≤ H) {c : H.EdgeColoring C} {x : V} {d : C}
    (hd : d ∈ missingColors c x) : d ∈ missingColors (c.ofLE hGH) x :=
  mem_missingColors_of_forall (c := c) (c' := c.ofLE hGH)
    (fun e hx he ↦ ⟨_, hx, (ofLE_apply hGH c e).symm.trans he⟩) hd

end EdgeColoring

/-- A simple graph is edge-colourable with `C` when it has a proper edge-colouring by `C`. -/
abbrev EdgeColorableWith (G : SimpleGraph V) (C : Type w) : Prop :=
  Nonempty (G.EdgeColoring C)

/-- A simple graph is edge-colourable by at most `k` colours when its line graph is colourable by
at most `k` colours. -/
abbrev EdgeColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.lineGraph.Colorable k

/-- Edge-colourability by at most `k` colours is equivalent to the existence of an edge-colouring
by `Fin k`. -/
theorem edgeColorable_iff_edgeColorableWith (G : SimpleGraph V) :
    G.EdgeColorable k ↔ G.EdgeColorableWith (Fin k) :=
  Iff.rfl

/-- The chromatic index of a simple graph is the chromatic number of its line graph. -/
noncomputable abbrev chromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  G.lineGraph.chromaticNumber

/-- Edge-colourability by zero colours characterizes the graph with no edges. -/
theorem edgeColorable_zero_iff : G.EdgeColorable 0 ↔ G = ⊥ := by
  unfold EdgeColorable
  rw [colorable_zero_iff, Set.isEmpty_coe_sort, edgeSet_eq_empty]

/-- A simple graph has chromatic index zero exactly when it has no edges. -/
theorem chromaticIndex_eq_zero_iff : G.chromaticIndex = 0 ↔ G = ⊥ := by
  rw [chromaticNumber_eq_zero_iff, Set.isEmpty_coe_sort, edgeSet_eq_empty]

/-- The graph with no edges has chromatic index zero. -/
theorem chromaticIndex_bot : (⊥ : SimpleGraph V).chromaticIndex = 0 :=
  chromaticIndex_eq_zero_iff.2 rfl

/-- Increasing the number of available colours preserves edge-colourability. -/
theorem EdgeColorable.mono (hkm : k ≤ m) (h : G.EdgeColorable k) : G.EdgeColorable m :=
  SimpleGraph.Colorable.mono hkm h

/-- Containment in another graph preserves edge-colourability. -/
theorem EdgeColorable.of_isContained (hGG' : G ⊑ G') (h : G'.EdgeColorable k) :
    G.EdgeColorable k := by
  obtain ⟨f⟩ := hGG'
  obtain ⟨c⟩ := h
  exact ⟨EdgeColoring.ofCopy f c⟩

/-- Restricting a graph preserves edge-colourability. -/
theorem EdgeColorable.of_le (hGH : G ≤ H) (h : H.EdgeColorable k) : G.EdgeColorable k :=
  h.of_isContained (IsContained.of_le hGH)

/-- Containment in another graph preserves edge-colourability by a given colour type. -/
theorem EdgeColorableWith.of_isContained (hGG' : G ⊑ G') (h : G'.EdgeColorableWith C) :
    G.EdgeColorableWith C := by
  obtain ⟨f⟩ := hGG'
  obtain ⟨c⟩ := h
  exact ⟨EdgeColoring.ofCopy f c⟩

/-- Restricting a graph preserves edge-colourability by a given colour type. -/
theorem EdgeColorableWith.of_le (hGH : G ≤ H) (h : H.EdgeColorableWith C) :
    G.EdgeColorableWith C :=
  h.of_isContained (IsContained.of_le hGH)

/-- Embedding the colour type preserves edge-colourability. -/
theorem EdgeColorableWith.of_embedding (f : C ↪ D) (h : G.EdgeColorableWith C) :
    G.EdgeColorableWith D :=
  ⟨G.lineGraph.recolorOfEmbedding f h.some⟩

namespace EdgeColoring

/-! ### Edge-colourings by `Option C`

An edge-colouring by `Option C` is an edge-colouring by `C` in which some edges may be left
uncoloured, marked by `none`. -/

/-- An edge-colouring by `Option C` that never uses `none` gives an edge-colouring by `C`. -/
theorem edgeColorableWith_of_forall_ne_none (c : G.EdgeColoring (Option C))
    (h : ∀ e, c e ≠ none) : G.EdgeColorableWith C :=
  ⟨mk (fun e ↦ (c e).get (Option.isSome_iff_ne_none.2 (h e))) fun _ _ _ hef he hf heq ↦
    ne_of_mem c hef he hf (by simpa using congrArg some heq)⟩

/-- A vertex with fewer neighbours than there are colours in `C` misses some colour of `C` in an
edge-colouring by `Option C`. -/
theorem exists_some_mem_missingColors [Finite C] (c : G.EdgeColoring (Option C)) {v : V}
    (h : (G.neighborSet v).ncard < Nat.card C) : ∃ a, some a ∈ missingColors c v := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.range (some : C → Option C) ⊆ incidentColors c v := by
    rintro _ ⟨a, rfl⟩
    have ha := hcon a
    rw [mem_missingColors] at ha
    push Not at ha
    exact mem_incidentColors.2 ha
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_range_of_injective (Option.some_injective C), incidentColors_eq_range,
    Set.ncard_range_of_injective (c.injective_neighborSet v), Nat.card_coe_set_eq] at hle
  omega

end EdgeColoring

/-- Graph and colour isomorphisms induce an equivalence of edge-colourings. -/
def edgeColoringCongr (f : G ≃g G') (g : C ≃ D) : G.EdgeColoring C ≃ G'.EdgeColoring D :=
  coloringCongr f.lineGraph g

/-- Transporting an edge-colouring applies the colour equivalence after relabelling the edge. -/
@[simp]
theorem edgeColoringCongr_apply (f : G ≃g G') (g : C ≃ D) (c : G.EdgeColoring C)
    (e : G'.edgeSet) : edgeColoringCongr f g c e = g (c (f.lineGraph.symm e)) :=
  (rfl)

/-- Inverse transport of an edge-colouring applies the inverse colour equivalence after relabelling
the edge. -/
@[simp]
theorem edgeColoringCongr_symm_apply (f : G ≃g G') (g : C ≃ D) (c : G'.EdgeColoring D)
    (e : G.edgeSet) : (edgeColoringCongr f g).symm c e = g.symm (c (f.lineGraph e)) :=
  (rfl)

/-- Graph and colour isomorphisms preserve edge-colourability by a given colour type. -/
theorem edgeColorableWith_congr (f : G ≃g G') (g : C ≃ D) :
    G.EdgeColorableWith C ↔ G'.EdgeColorableWith D :=
  (edgeColoringCongr f g).nonempty_congr

/-- Isomorphic graphs are edge-colourable by a given number of colours simultaneously. -/
theorem edgeColorable_congr (f : G ≃g G') : G.EdgeColorable k ↔ G'.EdgeColorable k :=
  edgeColorableWith_congr f (Equiv.refl _)

/-- Isomorphic graphs have the same chromatic index. -/
theorem chromaticIndex_congr (f : G ≃g G') : G.chromaticIndex = G'.chromaticIndex :=
  chromaticNumber_congr f.lineGraph

/-- Containment in another graph cannot increase the chromatic index. -/
theorem IsContained.chromaticIndex_mono (hGG' : G ⊑ G') :
    G.chromaticIndex ≤ G'.chromaticIndex :=
  chromaticNumber_mono_of_hom hGG'.some.lineGraph.toHom

/-- Passing to a subgraph cannot increase the chromatic index. -/
@[gcongr]
theorem chromaticIndex_mono (hGH : G ≤ H) : G.chromaticIndex ≤ H.chromaticIndex :=
  (IsContained.of_le hGH).chromaticIndex_mono

/-- The chromatic index is at most `k` exactly when the graph is edge-colourable by at most `k`
colours. -/
theorem chromaticIndex_le_iff_edgeColorable (G : SimpleGraph V) :
    G.chromaticIndex ≤ k ↔ G.EdgeColorable k :=
  chromaticNumber_le_iff_colorable

/-- The chromatic index is at least the degree of every vertex. -/
theorem degree_le_chromaticIndex (v : V) [Fintype (G.neighborSet v)] :
    (G.degree v : ℕ∞) ≤ G.chromaticIndex :=
  le_chromaticNumber_of_pairwise_adj (by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree])
    _ (G.pairwise_lineGraph_adj_neighborSet v)

/-- The chromatic index is at least the maximum degree. This is the lower bound in Vizing's
theorem. -/
theorem maxDegree_le_chromaticIndex [Fintype V] [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ G.chromaticIndex := by
  cases isEmpty_or_nonempty V with
  | inl => simp [maxDegree_of_subsingleton]
  | inr =>
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact G.degree_le_chromaticIndex v

end SimpleGraph
