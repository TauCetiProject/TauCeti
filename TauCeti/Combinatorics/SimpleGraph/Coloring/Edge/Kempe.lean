/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic

/-!
# Kempe chains of edge-colourings

For a proper edge-colouring `c` of a simple graph, this module records the colours present and
missing at a vertex, and the Kempe graph of two colours `a` and `b`: the spanning subgraph of the
edges coloured `a` or `b`. Each vertex has at most one edge of each colour, so the Kempe graph has
maximum degree at most `2`, and at most `1` at a vertex missing `a` or `b`.

Exchanging `a` and `b` on the edges of one connected component of the Kempe graph, the Kempe swap,
gives another proper edge-colouring. It fixes every other colour, and it changes nothing at the
vertices outside the component. A colour missing at both ends of an edge can be put on that edge.
These are the recolouring steps of the proof of Vizing's theorem.

The definitions and proofs are adapted from the Vizing's-theorem stack of Mathlib pull requests
[#43128](https://github.com/leanprover-community/mathlib4/pull/43128) and
[#43130](https://github.com/leanprover-community/mathlib4/pull/43130), by Yiyang He and
Daniel Raggi, to the `SimpleGraph.EdgeColoring` API of this library.

## Main declarations

* `SimpleGraph.EdgeColoring.incidentColors`, `SimpleGraph.EdgeColoring.missingColors`: the colours
  present and missing at a vertex.
* `SimpleGraph.EdgeColoring.missingColors_nonempty_of_degree_lt`: with more colours than the degree,
  some colour is missing.
* `SimpleGraph.EdgeColoring.kempeGraph`: the Kempe graph of two colours.
* `SimpleGraph.EdgeColoring.kempeSwap`: the Kempe swap at a vertex.
* `SimpleGraph.EdgeColoring.extendOfMissing`: a colouring of `G` minus an edge extends to `G` when
  one colour is missing at both ends of that edge, agreeing with it on the other edges
  (`extendOfMissing_apply_of_ne`) and giving the edge that colour (`extendOfMissing_apply_self`).
-/

public section

namespace SimpleGraph

namespace EdgeColoring

variable {V : Type*} {G H : SimpleGraph V} {α : Type*}

/-! ### Colours at a vertex -/

/-- The colours of the edges at `v`. -/
def incidentColors (c : G.EdgeColoring α) (v : V) : Set α :=
  {a | ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c e = a}

theorem mem_incidentColors {c : G.EdgeColoring α} {v : V} {a : α} :
    a ∈ incidentColors c v ↔ ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c e = a :=
  Iff.rfl

/-- The colours missing at `v`: the colours of no edge at `v`. -/
def missingColors (c : G.EdgeColoring α) (v : V) : Set α :=
  (incidentColors c v)ᶜ

theorem mem_missingColors {c : G.EdgeColoring α} {v : V} {a : α} :
    a ∈ missingColors c v ↔ ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → c e ≠ a := by
  simp only [missingColors, incidentColors, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists,
    not_and, ne_eq]

/-- At most `G.degree v` colours occur at `v`. -/
theorem ncard_incidentColors_le_degree (c : G.EdgeColoring α) (v : V)
    [Fintype (G.neighborSet v)] : (incidentColors c v).ncard ≤ G.degree v := by
  classical
  have h : incidentColors c v =
      Set.range fun e : G.incidenceSet v ↦ c ⟨e, G.incidenceSet_subset v e.property⟩ := by
    ext a
    constructor
    · rintro ⟨e, hv, rfl⟩
      exact ⟨⟨e, e.property, hv⟩, rfl⟩
    · rintro ⟨⟨e, he, hv⟩, rfl⟩
      exact ⟨⟨e, he⟩, hv, rfl⟩
  rw [h, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_incidenceSet_eq_degree]

/-- With more colours than the degree of `v`, some colour is missing at `v`. -/
theorem missingColors_nonempty_of_degree_lt [Fintype α] (c : G.EdgeColoring α) (v : V)
    [Fintype (G.neighborSet v)] (h : G.degree v < Fintype.card α) :
    (missingColors c v).Nonempty := by
  rw [missingColors, Set.nonempty_compl]
  intro huniv
  have hle := ncard_incidentColors_le_degree c v
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  omega

/-- At most one edge at `v` has a given colour, so at most one neighbour is joined to `v` by it. -/
theorem subsingleton_setOf_color (c : G.EdgeColoring α) (v : V) (a : α) :
    {w : V | ∃ e : G.edgeSet, (e : Sym2 V) = s(v, w) ∧ c e = a}.Subsingleton := by
  rintro w₁ ⟨e₁, he₁, hc₁⟩ w₂ ⟨e₂, he₂, hc₂⟩
  have he : e₁ = e₂ := by
    by_contra hne
    refine c.valid ⟨hne, v, ?_, ?_⟩ (hc₁.trans hc₂.symm)
    · rw [he₁]
      exact Sym2.mem_mk_left v w₁
    · rw [he₂]
      exact Sym2.mem_mk_left v w₂
  exact Sym2.congr_right.1 (he₁.symm.trans ((congrArg Subtype.val he).trans he₂))

/-! ### The Kempe graph of two colours -/

/-- The Kempe graph of the colours `a` and `b`: the spanning subgraph of the edges of `G`
coloured `a` or `b`. -/
def kempeGraph (c : G.EdgeColoring α) (a b : α) : SimpleGraph V where
  Adj v w := ∃ e : G.edgeSet, (e : Sym2 V) = s(v, w) ∧ (c e = a ∨ c e = b)
  symm.symm := by
    rintro v w ⟨e, he, hc⟩
    exact ⟨e, he.trans Sym2.eq_swap, hc⟩
  loopless := ⟨fun v ⟨e, he, _⟩ ↦ G.irrefl (G.mem_edgeSet.mp (he ▸ e.property))⟩

/-- Adjacency in the Kempe graph of `a` and `b`: an edge of `G` coloured `a` or `b`. -/
@[simp]
theorem kempeGraph_adj {c : G.EdgeColoring α} {a b : α} {v w : V} :
    (kempeGraph c a b).Adj v w ↔ ∃ e : G.edgeSet, (e : Sym2 V) = s(v, w) ∧ (c e = a ∨ c e = b) :=
  Iff.rfl

theorem kempeGraph_le (c : G.EdgeColoring α) (a b : α) : kempeGraph c a b ≤ G := by
  rintro v w ⟨e, he, -⟩
  exact G.mem_edgeSet.mp (he ▸ e.property)

/-- Each vertex has at most two neighbours in a Kempe graph. -/
theorem encard_neighborSet_kempeGraph_le_two (c : G.EdgeColoring α) (a b : α) (v : V) :
    ((kempeGraph c a b).neighborSet v).encard ≤ 2 := by
  have hA := subsingleton_setOf_color c v a
  have hB := subsingleton_setOf_color c v b
  have hsub : (kempeGraph c a b).neighborSet v ⊆
      {w | ∃ e : G.edgeSet, (e : Sym2 V) = s(v, w) ∧ c e = a} ∪
        {w | ∃ e : G.edgeSet, (e : Sym2 V) = s(v, w) ∧ c e = b} := by
    rintro w ⟨e, he, hc | hc⟩
    exacts [Or.inl ⟨e, he, hc⟩, Or.inr ⟨e, he, hc⟩]
  calc ((kempeGraph c a b).neighborSet v).encard
      ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ 1 + 1 :=
      add_le_add (Set.encard_le_one_iff_subsingleton.2 hA) (Set.encard_le_one_iff_subsingleton.2 hB)
    _ = 2 := one_add_one_eq_two

/-- A vertex missing one of the two colours has at most one neighbour in their Kempe graph. -/
theorem encard_neighborSet_kempeGraph_le_one (c : G.EdgeColoring α) {a b : α} {v : V}
    (h : a ∈ missingColors c v ∨ b ∈ missingColors c v) :
    ((kempeGraph c a b).neighborSet v).encard ≤ 1 := by
  obtain ⟨d, hsub⟩ : ∃ d, (kempeGraph c a b).neighborSet v ⊆
      {w | ∃ e : G.edgeSet, (e : Sym2 V) = s(v, w) ∧ c e = d} := by
    rcases h with h | h
    · refine ⟨b, ?_⟩
      rintro w ⟨e, he, hc | hc⟩
      · exact absurd hc (mem_missingColors.1 h e (he ▸ Sym2.mem_mk_left v w))
      · exact ⟨e, he, hc⟩
    · refine ⟨a, ?_⟩
      rintro w ⟨e, he, hc | hc⟩
      · exact ⟨e, he, hc⟩
      · exact absurd hc (mem_missingColors.1 h e (he ▸ Sym2.mem_mk_left v w))
  have hD := subsingleton_setOf_color c v d
  exact (Set.encard_le_encard hsub).trans (Set.encard_le_one_iff_subsingleton.2 hD)

/-! ### The Kempe swap -/

/-- The edges exchanged by the Kempe swap of `a` and `b` at `v`: those coloured `a` or `b` with an
end in the component of `v` in the Kempe graph. -/
def kempeEdges (c : G.EdgeColoring α) (a b : α) (v : V) : Set G.edgeSet :=
  {e | (c e = a ∨ c e = b) ∧ ∃ x ∈ (e : Sym2 V), (kempeGraph c a b).Reachable v x}

/-- Membership in the set of edges exchanged by a Kempe swap. -/
theorem mem_kempeEdges {c : G.EdgeColoring α} {a b : α} {v : V} {e : G.edgeSet} :
    e ∈ kempeEdges c a b v ↔
      (c e = a ∨ c e = b) ∧ ∃ x ∈ (e : Sym2 V), (kempeGraph c a b).Reachable v x :=
  Iff.rfl

/-- Both ends of an edge exchanged by a Kempe swap lie in the component of `v`. -/
theorem reachable_of_mem_kempeEdges {c : G.EdgeColoring α} {a b : α} {v : V} {e : G.edgeSet}
    (h : e ∈ kempeEdges c a b v) {y : V} (hy : y ∈ (e : Sym2 V)) :
    (kempeGraph c a b).Reachable v y := by
  obtain ⟨hc, x, hx, hreach⟩ := h
  by_cases hxy : x = y
  · exact hxy ▸ hreach
  · exact hreach.trans (Adj.reachable ⟨e, (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩, hc⟩)

/-- The colour of an edge after the Kempe swap of `a` and `b` at `v`. -/
private noncomputable def kempeSwapColor [DecidableEq α] (c : G.EdgeColoring α) (a b : α) (v : V)
    (e : G.edgeSet) : α :=
  open Classical in if e ∈ kempeEdges c a b v then Equiv.swap a b (c e) else c e

private theorem kempeSwapColor_of_mem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∈ kempeEdges c a b v) :
    kempeSwapColor c a b v e = Equiv.swap a b (c e) := by
  simp [kempeSwapColor, he]

private theorem kempeSwapColor_of_notMem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∉ kempeEdges c a b v) : kempeSwapColor c a b v e = c e := by
  simp [kempeSwapColor, he]

/-- A swapped colour is `a` or `b`. -/
private theorem swap_eq_or_eq_of_mem_kempeEdges [DecidableEq α] {c : G.EdgeColoring α} {a b : α}
    {v : V} {e : G.edgeSet} (he : e ∈ kempeEdges c a b v) :
    Equiv.swap a b (c e) = a ∨ Equiv.swap a b (c e) = b := by
  rcases he.1 with h | h <;> simp [h]

/-- An adjacent pair with exactly one edge exchanged keeps distinct colours. -/
private theorem kempeSwapColor_ne_of_mem_of_notMem [DecidableEq α] {c : G.EdgeColoring α}
    {a b : α} {v : V} {e₁ e₂ : G.edgeSet} {y : V} (hy₁ : y ∈ (e₁ : Sym2 V))
    (hy₂ : y ∈ (e₂ : Sym2 V)) (h₁ : e₁ ∈ kempeEdges c a b v) (h₂ : e₂ ∉ kempeEdges c a b v) :
    kempeSwapColor c a b v e₁ ≠ kempeSwapColor c a b v e₂ := by
  rw [kempeSwapColor_of_mem h₁, kempeSwapColor_of_notMem h₂]
  intro heq
  exact h₂ ⟨heq ▸ swap_eq_or_eq_of_mem_kempeEdges h₁, y, hy₂,
    reachable_of_mem_kempeEdges h₁ hy₁⟩

/-- The Kempe swap of `a` and `b` at `v`: exchange `a` and `b` on the edges of the component of
`v` in their Kempe graph. It is again a proper edge-colouring. -/
noncomputable def kempeSwap [DecidableEq α] (c : G.EdgeColoring α) (a b : α) (v : V) :
    G.EdgeColoring α :=
  mk (kempeSwapColor c a b v) fun e₁ e₂ y hne hy₁ hy₂ ↦ by
    by_cases h₁ : e₁ ∈ kempeEdges c a b v <;> by_cases h₂ : e₂ ∈ kempeEdges c a b v
    · rw [kempeSwapColor_of_mem h₁, kempeSwapColor_of_mem h₂]
      exact (Equiv.swap a b).injective.ne (ne_of_mem c hne hy₁ hy₂)
    · exact kempeSwapColor_ne_of_mem_of_notMem hy₁ hy₂ h₁ h₂
    · exact (kempeSwapColor_ne_of_mem_of_notMem hy₂ hy₁ h₂ h₁).symm
    · rw [kempeSwapColor_of_notMem h₁, kempeSwapColor_of_notMem h₂]
      exact ne_of_mem c hne hy₁ hy₂

private theorem kempeSwap_apply [DecidableEq α] (c : G.EdgeColoring α) (a b : α) (v : V)
    (e : G.edgeSet) : kempeSwap c a b v e = kempeSwapColor c a b v e := by
  simp [kempeSwap]

/-- The Kempe swap exchanges `a` and `b` on the edges of the component of `v`. -/
@[simp]
theorem kempeSwap_apply_of_mem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∈ kempeEdges c a b v) :
    kempeSwap c a b v e = Equiv.swap a b (c e) := by
  rw [kempeSwap_apply, kempeSwapColor_of_mem he]

/-- The Kempe swap keeps the colour of every edge it does not exchange. -/
@[simp]
theorem kempeSwap_apply_of_notMem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∉ kempeEdges c a b v) : kempeSwap c a b v e = c e := by
  rw [kempeSwap_apply, kempeSwapColor_of_notMem he]

/-- The Kempe swap at `v` keeps the colour of an edge with an end outside the component of
`v`. -/
theorem kempeSwap_apply_of_not_reachable [DecidableEq α] (c : G.EdgeColoring α) {a b : α}
    {v x : V} {e : G.edgeSet} (hx : x ∈ (e : Sym2 V)) (h : ¬ (kempeGraph c a b).Reachable v x) :
    kempeSwap c a b v e = c e := by
  rw [kempeSwap_apply, kempeSwapColor_of_notMem fun he ↦ h (reachable_of_mem_kempeEdges he hx)]

/-- The Kempe swap fixes every colour other than `a` and `b`. -/
theorem kempeSwap_apply_eq_iff_of_ne [DecidableEq α] (c : G.EdgeColoring α) {a b d : α} (v : V)
    (e : G.edgeSet) (hda : d ≠ a) (hdb : d ≠ b) : kempeSwap c a b v e = d ↔ c e = d := by
  rw [kempeSwap_apply]
  by_cases he : e ∈ kempeEdges c a b v
  · rw [kempeSwapColor_of_mem he]
    constructor
    · intro h
      rw [← Equiv.swap_apply_of_ne_of_ne hda hdb] at h
      exact (Equiv.swap a b).injective h
    · intro h
      rw [h, Equiv.swap_apply_of_ne_of_ne hda hdb]
  · rw [kempeSwapColor_of_notMem he]

/-- A colour other than `a` and `b` is missing at `w` after the swap exactly when it was before. -/
theorem mem_missingColors_kempeSwap_iff_of_ne [DecidableEq α] (c : G.EdgeColoring α) {a b d : α}
    (v w : V) (hda : d ≠ a) (hdb : d ≠ b) :
    d ∈ missingColors (kempeSwap c a b v) w ↔ d ∈ missingColors c w := by
  simp only [mem_missingColors, ne_eq, kempeSwap_apply_eq_iff_of_ne c v _ hda hdb]

/-- The Kempe swap at `v` changes nothing at a vertex outside the component of `v`. -/
theorem missingColors_kempeSwap_of_not_reachable [DecidableEq α] (c : G.EdgeColoring α)
    (a b : α) {v w : V} (h : ¬ (kempeGraph c a b).Reachable v w) :
    missingColors (kempeSwap c a b v) w = missingColors c w := by
  ext d
  simp only [mem_missingColors]
  refine forall_congr' fun e ↦ forall_congr' fun hw ↦ ?_
  rw [kempeSwap_apply_of_not_reachable c hw h]

/-! ### Colouring one more edge -/

/-- An edge `e` of `G` other than `f`, as an edge of `G` minus `f`. -/
def edgeOfNe {f : Sym2 V} (e : G.edgeSet) (h : (e : Sym2 V) ≠ f) :
    (G.deleteEdges {f}).edgeSet :=
  ⟨e, by
    rw [edgeSet_deleteEdges]
    exact ⟨e.property, h⟩⟩

@[simp]
theorem coe_edgeOfNe {f : Sym2 V} (e : G.edgeSet) (h : (e : Sym2 V) ≠ f) :
    (edgeOfNe e h : Sym2 V) = e :=
  (rfl)

/-- The colour function of `extendOfMissing`: `d` on `s(u, v)` and `c` on every other edge. -/
private noncomputable def extendColor {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    (d : α) (e : G.edgeSet) : α :=
  open Classical in if h : (e : Sym2 V) = s(u, v) then d else c (edgeOfNe e h)

/-- If a colour `d` is missing at both ends `u` and `v` of an edge, in an edge-colouring `c` of
`G` minus that edge, then `c` extends to an edge-colouring of `G` giving that edge colour `d`. -/
noncomputable def extendOfMissing {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    {d : α} (hu : d ∈ missingColors c u) (hv : d ∈ missingColors c v) : G.EdgeColoring α :=
  mk (extendColor c d) fun e₁ e₂ y hne hy₁ hy₂ ↦ by
    classical
    have hmiss : ∀ {x : V}, x ∈ s(u, v) → ∀ (e : G.edgeSet) (h : (e : Sym2 V) ≠ s(u, v)),
        x ∈ (e : Sym2 V) → c (edgeOfNe e h) ≠ d := by
      intro x hx e h hxe
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      exacts [mem_missingColors.1 hu _ hxe, mem_missingColors.1 hv _ hxe]
    by_cases h₁ : (e₁ : Sym2 V) = s(u, v) <;> by_cases h₂ : (e₂ : Sym2 V) = s(u, v)
    · exact absurd (Subtype.ext (h₁.trans h₂.symm)) hne
    · simpa [extendColor, h₁, h₂] using (hmiss (h₁ ▸ hy₁) e₂ h₂ hy₂).symm
    · simpa [extendColor, h₁, h₂] using hmiss (h₂ ▸ hy₂) e₁ h₁ hy₁
    · simp only [extendColor, h₁, h₂, dite_false]
      refine ne_of_mem c (fun h ↦ hne (Subtype.ext ?_)) (x := y) hy₁ hy₂
      exact congrArg (fun e : (G.deleteEdges {s(u, v)}).edgeSet ↦ (e : Sym2 V)) h

/-- The extension agrees with `c` on every edge other than `s(u, v)`. -/
theorem extendOfMissing_apply_of_ne {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    {d : α} (hu : d ∈ missingColors c u) (hv : d ∈ missingColors c v) (e : G.edgeSet)
    (h : (e : Sym2 V) ≠ s(u, v)) : extendOfMissing c hu hv e = c (edgeOfNe e h) := by
  simp [extendOfMissing, extendColor, h]

/-- The extension gives the edge `s(u, v)` the colour `d`. -/
@[simp]
theorem extendOfMissing_apply_self {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    {d : α} (hu : d ∈ missingColors c u) (hv : d ∈ missingColors c v) (huv : G.Adj u v) :
    extendOfMissing c hu hv ⟨s(u, v), huv⟩ = d := by
  simp [extendOfMissing, extendColor]

/-- If a colour `d` is missing at both ends `u` and `v` of an edge of `G`, in an edge-colouring of
`G` minus that edge, then `G` is edge-colourable by the same colours. -/
theorem edgeColorableWith_of_mem_missingColors {u v : V}
    (c : (G.deleteEdges {s(u, v)}).EdgeColoring α) {d : α} (hu : d ∈ missingColors c u)
    (hv : d ∈ missingColors c v) : G.EdgeColorableWith α :=
  ⟨extendOfMissing c hu hv⟩

/-! ### Missing colours under recolouring -/

/-- A colour missing at `x` for `c` is missing at `x` for `c'` when every edge at `x` that `c'`
gives this colour is matched by an edge at `x` that `c` gives this colour. -/
theorem mem_missingColors_of_forall {c : G.EdgeColoring α} {c' : H.EdgeColoring α} {x : V}
    {d : α} (h : ∀ e : H.edgeSet, x ∈ (e : Sym2 V) → c' e = d →
      ∃ f : G.edgeSet, x ∈ (f : Sym2 V) ∧ c f = d)
    (hd : d ∈ missingColors c x) : d ∈ missingColors c' x :=
  mem_missingColors.2 fun e hx he ↦
    let ⟨f, hf, hfd⟩ := h e hx he
    mem_missingColors.1 hd f hf hfd

/-- A colour missing at a vertex stays missing on a subgraph. -/
theorem mem_missingColors_ofLE (hGH : G ≤ H) {c : H.EdgeColoring α} {x : V} {d : α}
    (hd : d ∈ missingColors c x) : d ∈ missingColors (c.ofLE hGH) x :=
  mem_missingColors_of_forall (c := c) (c' := c.ofLE hGH)
    (fun e hx he ↦ ⟨_, hx, (ofLE_apply hGH c e).symm.trans he⟩) hd

/-- If `a` is missing at `v`, then `b` is missing at `v` after the Kempe swap of `a` and `b` at
`v`. -/
theorem mem_missingColors_kempeSwap_self [DecidableEq α] {c : G.EdgeColoring α} {a b : α}
    {v : V} (h : a ∈ missingColors c v) : b ∈ missingColors (kempeSwap c a b v) v := by
  refine mem_missingColors.2 fun e hv hb ↦ ?_
  rw [kempeSwap_apply] at hb
  by_cases he : e ∈ kempeEdges c a b v
  · rw [kempeSwapColor_of_mem he] at hb
    exact mem_missingColors.1 h e hv
      ((Equiv.swap a b).injective (hb.trans (Equiv.swap_apply_left a b).symm))
  · rw [kempeSwapColor_of_notMem he] at hb
    exact he (mem_kempeEdges.2 ⟨Or.inr hb, v, hv, .refl v⟩)

/-! ### Recolouring one edge -/

/-- An edge `s(u, x)` can be recoloured by a colour `d` missing at both ends, keeping the colour
of every other edge. -/
theorem exists_recolor {c : G.EdgeColoring α} {u x : V} {d : α} (hu : d ∈ missingColors c u)
    (hx : d ∈ missingColors c x) :
    ∃ c' : G.EdgeColoring α, (∀ e : G.edgeSet, (e : Sym2 V) = s(u, x) → c' e = d) ∧
      ∀ e : G.edgeSet, (e : Sym2 V) ≠ s(u, x) → c' e = c e := by
  have hle := G.deleteEdges_le {s(u, x)}
  refine ⟨extendOfMissing (c.ofLE hle) (mem_missingColors_ofLE hle hu)
    (mem_missingColors_ofLE hle hx), fun e he ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨e, he'⟩ := e
    subst he
    exact extendOfMissing_apply_self _ _ _ he'
  · rw [extendOfMissing_apply_of_ne _ _ _ _ he, ofLE_apply]
    exact congrArg c (Subtype.ext (coe_edgeOfNe e he))

/-- After recolouring one edge by `d`, every other colour missing at a vertex stays missing. -/
theorem mem_missingColors_of_recolor {c c' : G.EdgeColoring α} {u x y : V} {d d' : α}
    (hc'd : ∀ e : G.edgeSet, (e : Sym2 V) = s(u, x) → c' e = d)
    (hc' : ∀ e : G.edgeSet, (e : Sym2 V) ≠ s(u, x) → c' e = c e) (hdd' : d' ≠ d)
    (h : d' ∈ missingColors c y) : d' ∈ missingColors c' y := by
  refine mem_missingColors_of_forall (fun e hy he ↦ ⟨e, hy, ?_⟩) h
  by_cases hex : (e : Sym2 V) = s(u, x)
  · exact absurd ((hc'd e hex).symm.trans he) hdd'.symm
  · exact (hc' e hex).symm.trans he

end EdgeColoring

end SimpleGraph
