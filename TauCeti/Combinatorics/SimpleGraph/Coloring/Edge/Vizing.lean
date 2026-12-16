/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Kempe
import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Recolor
import Mathlib.GroupTheory.Perm.List

/-!
# Vizing's theorem

A finite simple graph of maximum degree `Δ` is edge-colourable by `Δ + 1` colours (Vizing, 1964;
Bondy–Murty, *Graph Theory with Applications*, Theorem 6.2, p. 93; Diestel, *Graph Theory*,
Theorem 5.3.2, p. 132). Together with `SimpleGraph.maxDegree_le_chromaticIndex` this gives
`Δ ≤ χ' ≤ Δ + 1`.

More generally, a graph on a finite vertex type in which every vertex has fewer neighbours than
there are colours is edge-colourable by those colours
(`SimpleGraph.edgeColorableWith_of_forall_degree_lt`).

The proof is the fan argument of Diestel's proof of Theorem 5.3.2, pp. 132–133, by induction on the
number of edges. An edge-colouring of the graph minus one edge `x y₀` is recorded as an
edge-colouring by `Option α` in which `none` marks the uncoloured edge, so that every colouring in
the argument lives on the same graph. Every vertex misses some colour of `α`. If the graph had no
edge-colouring by `α`, then for every such colouring with uncoloured edge `x y`, a colour `a`
missing at `x` and a colour `b` missing at `y`, the Kempe chain of `b` and `a` from `y` would end at
`x`: otherwise the Kempe swap there frees `a` at `y`, and `a` colours `x y`. A fan at `x` is a
sequence `y₀, …, y_l` of distinct neighbours of `x` in which the edge `x yᵢ₊₁` has a colour missing
at `yᵢ`; shifting these colours along the fan moves the uncoloured edge to `x y_l`. A fan that
cannot be extended leads to a contradiction: the colour missing at `y_l` is either missing at `x`,
so that it colours `x y_l`, or it is the colour of an earlier edge `x yⱼ`, and then the two Kempe
chains of the colourings with uncoloured edges `x y_l` and `x yⱼ₋₁` put three vertices with at most
one Kempe neighbour each into one Kempe component
(`SimpleGraph.EdgeColoring.eq_or_eq_of_reachable_kempeGraph`).

The Kempe swaps and single-edge recolourings used here are those of `Edge/Kempe.lean` and
`Edge/Recolor.lean`, adapted there from the Vizing's-theorem stack of Mathlib pull requests
[#43128](https://github.com/leanprover-community/mathlib4/pull/43128) and
[#43130](https://github.com/leanprover-community/mathlib4/pull/43130) by Yiyang He and
Daniel Raggi.

## Main declarations

* `SimpleGraph.edgeColorableWith_of_forall_degree_lt`: with more colours than the degree of every
  vertex, a graph on a finite vertex type is edge-colourable.
* `SimpleGraph.edgeColorable_maxDegree_add_one`: a finite graph is edge-colourable by
  `G.maxDegree + 1` colours.
* `SimpleGraph.chromaticIndex_le_maxDegree_add_one`: the upper bound in Vizing's theorem.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {α β : Type*}

namespace EdgeColoring

/-! ### Edge-colourings with one uncoloured edge -/

/-- An edge-colouring by `Option α` that never uses `none` gives an edge-colouring by `α`. -/
private theorem edgeColorableWith_of_forall_ne_none (c : G.EdgeColoring (Option α))
    (h : ∀ e, c e ≠ none) : G.EdgeColorableWith α :=
  ⟨mk (fun e ↦ (c e).get (Option.isSome_iff_ne_none.2 (h e))) fun _ _ _ hef he hf heq ↦
    ne_of_mem c hef he hf (by simpa using congrArg some heq)⟩

/-- A vertex with fewer neighbours than there are colours in `α` misses some colour of `α` in an
edge-colouring by `Option α`. -/
private theorem exists_some_mem_missingColors [Finite α] (c : G.EdgeColoring (Option α)) {v : V}
    (h : (G.neighborSet v).ncard < Nat.card α) : ∃ a, some a ∈ missingColors c v := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.range (some : α → Option α) ⊆ incidentColors c v := by
    rintro _ ⟨a, rfl⟩
    have ha := hcon a
    rw [mem_missingColors] at ha
    push Not at ha
    exact mem_incidentColors.2 ha
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_range_of_injective (Option.some_injective α), incidentColors_eq_range,
    Set.ncard_range_of_injective (c.injective_neighborSet v), Nat.card_coe_set_eq] at hle
  omega

/-- If the only uncoloured edge is `s(x, y)` and a colour of `α` is missing at both `x` and `y`,
then that colour completes the colouring. -/
private theorem edgeColorableWith_of_mem_missingColors_both {c : G.EdgeColoring (Option α)}
    {x y : V} (hnone : ∀ e : G.edgeSet, c e = none → (e : Sym2 V) = s(x, y)) {a : α}
    (hx : some a ∈ missingColors c x) (hy : some a ∈ missingColors c y) :
    G.EdgeColorableWith α := by
  obtain ⟨c', hc'xy, hc'⟩ := exists_recolor hx hy
  refine edgeColorableWith_of_forall_ne_none c' fun e he ↦ ?_
  by_cases hex : (e : Sym2 V) = s(x, y)
  · exact Option.some_ne_none a ((hc'xy e hex).symm.trans he)
  · exact hex (hnone e ((hc' e hex).symm.trans he))

/-- If `G` has no edge-colouring by `α`, the only uncoloured edge of `c` is `s(x, y)`, the colour
`a` is missing at `x` and `b` at `y`, then `x` lies in the component of `y` in the Kempe graph of
`b` and `a`: otherwise the Kempe swap at `y` frees `a` at `y`, and `a` colours `s(x, y)`. -/
private theorem reachable_kempeGraph_of_not_edgeColorableWith (hcol : ¬ G.EdgeColorableWith α)
    {c : G.EdgeColoring (Option α)} {x y : V}
    (hnone : ∀ e : G.edgeSet, c e = none → (e : Sym2 V) = s(x, y)) {a b : α}
    (ha : some a ∈ missingColors c x) (hb : some b ∈ missingColors c y) :
    (kempeGraph c (some b) (some a)).Reachable y x := by
  classical
  by_contra hr
  refine hcol (edgeColorableWith_of_mem_missingColors_both (c := kempeSwap c (some b) (some a) y)
    (fun e he ↦ hnone e ?_) ?_ (mem_missingColors_kempeSwap_self hb))
  · rwa [kempeSwap_apply_eq_iff_of_ne c y e (Option.some_ne_none b).symm
      (Option.some_ne_none a).symm] at he
  · rwa [missingColors_kempeSwap_of_not_reachable c _ _ hr]

/-! ### Permuting the colours at a vertex -/

/-- Equal ends give equal colours, whatever the proofs of adjacency. -/
private theorem apply_mk_congr (c : G.EdgeColoring β) {x z z' : V} (h : z = z')
    (hz : G.Adj x z) (hz' : G.Adj x z') : c ⟨s(x, z), hz⟩ = c ⟨s(x, z'), hz'⟩ := by
  subst h
  rfl

/-- Two edges at `x` of the same colour are equal. -/
private theorem eq_of_apply_mk_eq (c : G.EdgeColoring β) {x z z' : V} (hz : G.Adj x z)
    (hz' : G.Adj x z') (h : c ⟨s(x, z), hz⟩ = c ⟨s(x, z'), hz'⟩) : z = z' :=
  congrArg Subtype.val (c.injective_neighborSet x (a₁ := ⟨z, hz⟩) (a₂ := ⟨z', hz'⟩) h)

/-- An edge `e` at `x` joins `x` to its other end. -/
private theorem adj_other {x : V} {e : Sym2 V} (he : e ∈ G.edgeSet) (h : x ∈ e) :
    G.Adj x (Sym2.Mem.other h) := by
  rw [← mem_edgeSet, Sym2.other_spec h]
  exact he

/-- `d` is obtained from `c` by giving each edge `s(x, z)` the colour of `s(x, σ z)`, where `σ`
permutes the neighbours of `x`, and keeping every edge away from `x`. -/
private structure IsRotation (c d : G.EdgeColoring β) (x : V) (σ : Equiv.Perm V) : Prop where
  adj : ∀ z, G.Adj x z → G.Adj x (σ z)
  apply_of_notMem : ∀ e : G.edgeSet, x ∉ (e : Sym2 V) → d e = c e
  apply_mk : ∀ z (h : G.Adj x z) (h' : G.Adj x (σ z)), d ⟨s(x, z), h⟩ = c ⟨s(x, σ z), h'⟩

/-- A rotation at `x` by `σ` is an edge-colouring when each new colour at a neighbour `z` of `x` is
the old one or is missing at `z`. -/
private theorem exists_isRotation (c : G.EdgeColoring β) (x : V) (σ : Equiv.Perm V)
    (hσ : ∀ z, G.Adj x z → G.Adj x (σ z))
    (hval : ∀ z (h : G.Adj x z), c ⟨s(x, σ z), hσ z h⟩ = c ⟨s(x, z), h⟩ ∨
      c ⟨s(x, σ z), hσ z h⟩ ∈ missingColors c z) :
    ∃ d : G.EdgeColoring β, IsRotation c d x σ := by
  classical
  let f : G.edgeSet → β := fun e ↦ if h : x ∈ (e : Sym2 V) then
    c ⟨s(x, σ (Sym2.Mem.other h)), hσ _ (adj_other e.property h)⟩ else c e
  have hf₁ : ∀ e : G.edgeSet, x ∉ (e : Sym2 V) → f e = c e := fun e h ↦ dite_eq_right h
  have hf₂ : ∀ z (h : G.Adj x z) (h' : G.Adj x (σ z)), f ⟨s(x, z), h⟩ = c ⟨s(x, σ z), h'⟩ := by
    intro z h h'
    have hx : x ∈ s(x, z) := Sym2.mem_mk_left x z
    refine (dite_eq_left hx).trans (apply_mk_congr c ?_ _ _)
    rw [Sym2.congr_right.1 (Sym2.other_spec hx)]
  refine ⟨mk f fun e₁ e₂ y hne hy₁ hy₂ ↦ ?_, ⟨hσ, fun e h ↦ (congrFun (coe_mk f _) e).trans
    (hf₁ e h), fun z h h' ↦ (congrFun (coe_mk f _) _).trans (hf₂ z h h')⟩⟩
  obtain ⟨e₁, he₁⟩ := e₁
  obtain ⟨e₂, he₂⟩ := e₂
  -- An edge `s(x, y)` at `x` against an edge `e` at `y` away from `x`.
  have hmixed : ∀ (y : V) (he : G.Adj x y) (e : G.edgeSet), y ∈ (e : Sym2 V) →
      e ≠ ⟨s(x, y), he⟩ → c ⟨s(x, σ y), hσ y he⟩ ≠ c e := by
    intro y he e hy hne
    rcases hval y he with h | h
    · rw [h]
      exact ne_of_mem c hne.symm (Sym2.mem_mk_right x y) hy
    · exact (mem_missingColors.1 h e hy).symm
  by_cases h₁ : x ∈ e₁ <;> by_cases h₂ : x ∈ e₂
  · obtain ⟨z₁, rfl⟩ := Sym2.mem_iff_exists.1 h₁
    obtain ⟨z₂, rfl⟩ := Sym2.mem_iff_exists.1 h₂
    rw [hf₂ z₁ he₁ (hσ z₁ he₁), hf₂ z₂ he₂ (hσ z₂ he₂)]
    refine ne_of_mem c (fun h ↦ hne ?_) (Sym2.mem_mk_left x _) (Sym2.mem_mk_left x _)
    obtain rfl := σ.injective (Sym2.congr_right.1 (congrArg Subtype.val h))
    rfl
  · obtain ⟨z₁, rfl⟩ := Sym2.mem_iff_exists.1 h₁
    obtain rfl : y = z₁ := (Sym2.mem_iff.1 hy₁).resolve_left fun h ↦ h₂ (h ▸ hy₂)
    rw [hf₂ y he₁ (hσ y he₁), hf₁ ⟨e₂, he₂⟩ h₂]
    exact hmixed y he₁ _ hy₂ hne.symm
  · obtain ⟨z₂, rfl⟩ := Sym2.mem_iff_exists.1 h₂
    obtain rfl : y = z₂ := (Sym2.mem_iff.1 hy₂).resolve_left fun h ↦ h₁ (h ▸ hy₁)
    rw [hf₂ y he₂ (hσ y he₂), hf₁ ⟨e₁, he₁⟩ h₁]
    exact (hmixed y he₂ _ hy₁ hne).symm
  · rw [hf₁ ⟨e₁, he₁⟩ h₁, hf₁ ⟨e₂, he₂⟩ h₂]
    exact ne_of_mem c hne hy₁ hy₂

namespace IsRotation

variable {c d : G.EdgeColoring β} {x : V} {σ : Equiv.Perm V}

/-- A rotation at `x` keeps every colour missing at `x`. -/
private theorem mem_missingColors_self (hd : IsRotation c d x σ) {p : β}
    (hp : p ∈ missingColors c x) : p ∈ missingColors d x := by
  refine mem_missingColors.2 fun e hxe he ↦ ?_
  obtain ⟨e, he'⟩ := e
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxe
  rw [hd.apply_mk z he' (hd.adj z he')] at he
  exact mem_missingColors.1 hp _ (Sym2.mem_mk_left _ _) he

/-- A colour missing at `z ≠ x` stays missing after a rotation at `x`, unless `s(x, z)` takes it. -/
private theorem mem_missingColors_of_ne (hd : IsRotation c d x σ) {z : V} (hzx : z ≠ x) {p : β}
    (hp : p ∈ missingColors c z) (hσz : ∀ h : G.Adj x (σ z), c ⟨s(x, σ z), h⟩ ≠ p) :
    p ∈ missingColors d z := by
  refine EdgeColoring.mem_missingColors.2 fun e hze he ↦ ?_
  obtain ⟨e, he'⟩ := e
  by_cases hx : x ∈ e
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hx
    obtain rfl : z = w := (Sym2.mem_iff.1 hze).resolve_left hzx
    exact hσz _ ((hd.apply_mk z he' (hd.adj z he')).symm.trans he)
  · rw [hd.apply_of_notMem _ hx] at he
    exact EdgeColoring.mem_missingColors.1 hp _ hze he

/-- If `s(x, y₀)` is the only edge of colour `q` and `σ` sends only `z₀` to `y₀`, then `s(x, z₀)` is
the only edge of colour `q` after the rotation. -/
private theorem eq_of_apply_eq (hd : IsRotation c d x σ) {q : β} {y₀ z₀ : V}
    (hq : ∀ e : G.edgeSet, c e = q → (e : Sym2 V) = s(x, y₀)) (hz₀ : ∀ z, σ z = y₀ → z = z₀)
    (e : G.edgeSet) (he : d e = q) : (e : Sym2 V) = s(x, z₀) := by
  obtain ⟨e, he'⟩ := e
  by_cases hx : x ∈ e
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hx
    rw [hd.apply_mk z he' (hd.adj z he')] at he
    have := hq _ he
    simp only at this ⊢
    rw [hz₀ z (Sym2.congr_right.1 this)]
  · rw [hd.apply_of_notMem _ hx] at he
    have := hq _ he
    simp only at this
    exact absurd (this ▸ Sym2.mem_mk_left x y₀) hx

/-- An edge of the Kempe graph of a rotation at `x` that avoids `x` is an edge of the Kempe graph
of `c`. -/
private theorem kempeGraph_adj_of_ne (hd : IsRotation c d x σ) {p q : β} {v w : V}
    (h : (kempeGraph d p q).Adj v w) (hv : v ≠ x) (hw : w ≠ x) : (kempeGraph c p q).Adj v w := by
  obtain ⟨hvw, hpq⟩ := EdgeColoring.kempeGraph_adj.1 h
  refine EdgeColoring.kempeGraph_adj.2 ⟨hvw, ?_⟩
  rwa [← hd.apply_of_notMem _ fun hx ↦
    (Sym2.mem_iff.1 hx).elim (fun h ↦ hv h.symm) fun h ↦ hw h.symm]

end IsRotation

/-- If every edge of `H` away from `x` is an edge of `K`, and `u` is the only neighbour of `x` in
`H`, then a vertex `y ≠ x` joined to `x` in `H` is joined to `u` in `K`. -/
private theorem reachable_of_reachable_of_adj {H K : SimpleGraph V} {x u y : V}
    (hHK : ∀ v w, H.Adj v w → v ≠ x → w ≠ x → K.Adj v w) (hx : ∀ v, H.Adj v x → v = u)
    (hy : y ≠ x) (h : H.Reachable y x) : K.Reachable y u := by
  suffices H' : ∀ {a b : V}, H.Walk a b → b = x → a ≠ x → K.Reachable a u from
    H' h.some rfl hy
  intro a b p
  induction p with
  | nil => exact fun h₁ h₂ ↦ absurd h₁ h₂
  | @cons a b _ hab _ ih =>
    intro hc ha
    by_cases hb : b = x
    · subst hb
      obtain rfl := hx a hab
      exact Reachable.refl _
    · exact (hHK a b hab ha hb).reachable.trans (ih hc hb)

/-- Kempe chains through a rotation. Let `q` be missing at `x` and let `s(x, z₁)` be the edge of
colour `p` at `x`. If `y ≠ x` is joined to `x` in the Kempe graph of `p` and `q` of a rotation of
`c` at `x` by `σ`, then `y` is joined to `σ⁻¹ z₁` in the Kempe graph of `c`: the only Kempe edge at
`x` after the rotation is the one to `σ⁻¹ z₁`, and the other Kempe edges are those of `c`. -/
private theorem IsRotation.reachable_kempeGraph {c d : G.EdgeColoring β} {x : V}
    {σ : Equiv.Perm V} (hd : IsRotation c d x σ) {p q : β} (hq : q ∈ missingColors c x)
    {z₁ : V} (hz₁ : G.Adj x z₁) (hcz₁ : c ⟨s(x, z₁), hz₁⟩ = p) {y : V} (hy : y ≠ x)
    (h : (kempeGraph d p q).Reachable y x) : (kempeGraph c p q).Reachable y (σ.symm z₁) := by
  refine reachable_of_reachable_of_adj (fun v w h hv hw ↦ hd.kempeGraph_adj_of_ne h hv hw)
    (fun v hv ↦ ?_) hy h
  obtain ⟨hxv, hc⟩ := EdgeColoring.kempeGraph_adj.1 hv.symm
  rw [hd.apply_mk v hxv (hd.adj v hxv)] at hc
  rcases hc with hc | hc
  · exact (Equiv.eq_symm_apply σ).2 (eq_of_apply_mk_eq c _ hz₁ (hc.trans hcz₁.symm))
  · exact absurd hc (EdgeColoring.mem_missingColors.1 hq _ (Sym2.mem_mk_left _ _))

/-! ### Fans -/

section Fan

variable (c : G.EdgeColoring (Option α)) (x y₀ : V) (m : V → α)

/-- A fan at `x` starting at `y₀` (with respect to a choice `m v` of a colour missing at each
vertex `v`) is a list `y₀ :: t` of distinct neighbours of `x` in which each edge `x yᵢ₊₁` has the
colour `m yᵢ`. -/
private def IsFan (t : List V) : Prop :=
  (y₀ :: t).Nodup ∧ (∀ z ∈ y₀ :: t, G.Adj x z) ∧
    (y₀ :: t).IsChain fun y z ↦ ∀ h : G.Adj x z, c ⟨s(x, z), h⟩ = some (m y)

variable {c x y₀ m}

/-- The fan consisting of `y₀` alone. -/
private theorem isFan_nil (hxy₀ : G.Adj x y₀) : IsFan c x y₀ m [] :=
  ⟨List.nodup_singleton y₀, by simpa using hxy₀, List.isChain_singleton y₀⟩

/-- The prefix `y₀, …, yⱼ` of a fan is a fan. -/
private theorem IsFan.take {t : List V} (ht : IsFan c x y₀ m t) (j : ℕ) :
    IsFan c x y₀ m (t.take j) := by
  have hsub : (y₀ :: t.take j).Sublist (y₀ :: t) := by
    rw [← List.take_succ_cons]
    exact List.take_sublist _ _
  refine ⟨ht.1.sublist hsub, fun z hz ↦ ht.2.1 z (hsub.subset hz), ?_⟩
  rw [← List.take_succ_cons]
  exact ht.2.2.take _

/-- The cyclic shift of a fan sends neighbours of `x` to neighbours of `x`. -/
private theorem IsFan.adj_formPerm [DecidableEq V] {t : List V} (ht : IsFan c x y₀ m t) (z : V)
    (hz : G.Adj x z) : G.Adj x ((y₀ :: t).formPerm z) := by
  by_cases hzl : z ∈ y₀ :: t
  · exact ht.2.1 _ (List.formPerm_apply_mem_of_mem hzl)
  · rwa [List.formPerm_apply_of_notMem hzl]

/-- Along the cyclic shift of a fan, the new colour of each edge `x z` is the old one or is missing
at `z`, provided `s(x, y₀)` is the only uncoloured edge: the edge `x yᵢ` receives `m yᵢ`, and the
last edge `x y_l` receives `none`. -/
private theorem IsFan.formPerm_valid [DecidableEq V] {t : List V} (ht : IsFan c x y₀ m t)
    (hm : ∀ v, some (m v) ∈ missingColors c v) (hxy₀ : G.Adj x y₀)
    (hc₀ : c ⟨s(x, y₀), hxy₀⟩ = none)
    (hnone : ∀ e : G.edgeSet, c e = none → (e : Sym2 V) = s(x, y₀)) (z : V) (hz : G.Adj x z) :
    c ⟨s(x, (y₀ :: t).formPerm z), ht.adj_formPerm z hz⟩ = c ⟨s(x, z), hz⟩ ∨
      c ⟨s(x, (y₀ :: t).formPerm z), ht.adj_formPerm z hz⟩ ∈ missingColors c z := by
  set l := y₀ :: t
  by_cases hzl : z ∈ l
  · by_cases hzyl : z = l.getLast (List.cons_ne_nil y₀ t)
    · have hσz : l.formPerm z = y₀ := hzyl ▸ List.formPerm_apply_getLast y₀ t
      by_cases hzy₀ : z = y₀
      · exact Or.inl (apply_mk_congr c (hσz.trans hzy₀.symm) _ _)
      · right
        rw [apply_mk_congr c hσz _ hxy₀, hc₀]
        refine mem_missingColors.2 fun e hze he ↦ ?_
        rw [hnone e he] at hze
        exact (Sym2.mem_iff.1 hze).elim (G.ne_of_adj hz).symm hzy₀
    · right
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzl
      have hi' : i + 1 < l.length := by
        refine lt_of_le_of_ne hi fun h ↦ hzyl ?_
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [apply_mk_congr c (List.formPerm_apply_lt_getElem l ht.1 i hi') _
        (ht.2.1 _ (List.getElem_mem _)), ht.2.2.getElem i hi']
      exact hm _
  · exact Or.inl (apply_mk_congr c (List.formPerm_apply_of_notMem hzl) _ _)

/-- Shifting the colours along a fan. If the only uncoloured edge is `s(x, y₀)`, the rotation at
`x` by the cyclic shift of the fan gives each edge `x yᵢ` the colour of `x yᵢ₊₁` and leaves only
`x y_l` uncoloured. Every colour missing at `x` stays missing there, and `m y_l` is missing at
`y_l`. -/
private theorem IsFan.exists_shift [DecidableEq V] {t : List V} (ht : IsFan c x y₀ m t)
    (hm : ∀ v, some (m v) ∈ missingColors c v) (hxy₀ : G.Adj x y₀)
    (hc₀ : c ⟨s(x, y₀), hxy₀⟩ = none)
    (hnone : ∀ e : G.edgeSet, c e = none → (e : Sym2 V) = s(x, y₀)) :
    ∃ d : G.EdgeColoring (Option α), IsRotation c d x (y₀ :: t).formPerm ∧
      (∀ e : G.edgeSet, d e = none →
        (e : Sym2 V) = s(x, (y₀ :: t).getLast (List.cons_ne_nil y₀ t))) ∧
      some (m ((y₀ :: t).getLast (List.cons_ne_nil y₀ t))) ∈
        missingColors d ((y₀ :: t).getLast (List.cons_ne_nil y₀ t)) := by
  set yl := (y₀ :: t).getLast (List.cons_ne_nil y₀ t)
  have hσyl : (y₀ :: t).formPerm yl = y₀ := List.formPerm_apply_getLast y₀ t
  obtain ⟨d, hd⟩ := exists_isRotation c x _ ht.adj_formPerm (ht.formPerm_valid hm hxy₀ hc₀ hnone)
  refine ⟨d, hd, hd.eq_of_apply_eq hnone fun z hz ↦
    (List.formPerm_eq_head_iff_eq_getLast t z y₀).1 hz, ?_⟩
  refine hd.mem_missingColors_of_ne (G.ne_of_adj (ht.2.1 _ (List.getLast_mem _))).symm (hm yl)
    fun h he ↦ ?_
  rw [apply_mk_congr c hσyl _ hxy₀, hc₀] at he
  exact Option.some_ne_none _ he.symm

/-- If the colour `m y_l` missing at the last vertex `y_l` of a fan is the colour of an edge `x z`
with `z` on the fan, then `z = yⱼ₊₁` with `j + 1 < l` and `m yⱼ = m y_l`: `z ≠ y₀` because `x y₀` is
uncoloured, and `z ≠ y_l` because `m y_l` is missing at `y_l`. -/
private theorem IsFan.exists_getElem_of_mem {t : List V} (ht : IsFan c x y₀ m t)
    (hm : ∀ v, some (m v) ∈ missingColors c v) (hxy₀ : G.Adj x y₀)
    (hc₀ : c ⟨s(x, y₀), hxy₀⟩ = none) {z : V} (hzl : z ∈ y₀ :: t) (hz : G.Adj x z)
    (hcz : c ⟨s(x, z), hz⟩ = some (m ((y₀ :: t).getLast (List.cons_ne_nil y₀ t)))) :
    ∃ j, ∃ hj : j + 2 < (y₀ :: t).length, (y₀ :: t)[j + 1] = z ∧
      m (y₀ :: t)[j] = m ((y₀ :: t).getLast (List.cons_ne_nil y₀ t)) := by
  set l := y₀ :: t
  set yl := l.getLast (List.cons_ne_nil y₀ t) with hyl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzl
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := by
    rcases j with _ | j
    · rw [← apply_mk_congr c (List.getElem_cons_zero y₀ t _).symm hxy₀ hz, hc₀] at hcz
      exact absurd hcz (Option.some_ne_none _).symm
    · exact ⟨j, rfl⟩
  refine ⟨j, ?_, rfl, Option.some_injective _ ((ht.2.2.getElem j hj hz).symm.trans hcz)⟩
  by_contra hlt
  have hlen : (y₀ :: t).length = l.length := rfl
  have hjl : l[j + 1] = yl := by
    rw [hyl, List.getLast_eq_getElem]
    congr 1
    omega
  exact mem_missingColors.1 (hm yl) ⟨s(x, l[j + 1]), hz⟩
    (by rw [← hjl]; exact Sym2.mem_mk_right _ _) hcz

/-- The fan `y₀ :: t` cannot end in a vertex `y_l` whose chosen missing colour `m y_l` is the colour
of an edge `x z` with `z` on the fan, if `G` has no edge-colouring by `α`. Here `z = yⱼ₊₁` with
`j + 1 < l`, and the Kempe graph of `m y_l` and a colour `a` missing at `x` would contain `x`, `yⱼ`
and `y_l` in one component: the shift along the whole fan joins `y_l` to `x` through `yⱼ`, and the
shift along `y₀, …, yⱼ` joins `yⱼ` to `x` through `z`. All three miss one of the two colours. -/
private theorem IsFan.false_of_mem {t : List V} (ht : IsFan c x y₀ m t)
    (hcol : ¬ G.EdgeColorableWith α) (hm : ∀ v, some (m v) ∈ missingColors c v)
    (hxy₀ : G.Adj x y₀) (hc₀ : c ⟨s(x, y₀), hxy₀⟩ = none)
    (hnone : ∀ e : G.edgeSet, c e = none → (e : Sym2 V) = s(x, y₀)) {a : α}
    (ha : some a ∈ missingColors c x) {z : V} (hzl : z ∈ y₀ :: t) (hz : G.Adj x z)
    (hcz : c ⟨s(x, z), hz⟩ = some (m ((y₀ :: t).getLast (List.cons_ne_nil y₀ t)))) : False := by
  classical
  obtain ⟨j, hj', rfl, hmw⟩ := ht.exists_getElem_of_mem hm hxy₀ hc₀ hzl hz hcz
  set l := y₀ :: t
  set yl := l.getLast (List.cons_ne_nil y₀ t) with hyl
  set w := l[j]
  have hwyl : w ≠ yl := by
    rw [hyl, List.getLast_eq_getElem]
    intro h
    have := (ht.1.getElem_inj_iff).1 h
    omega
  have hwx : w ≠ x := (G.ne_of_adj (ht.2.1 _ (List.getElem_mem _))).symm
  have hylx : yl ≠ x := (G.ne_of_adj (ht.2.1 _ (List.getLast_mem _))).symm
  -- The Kempe chain from `y_l` after the shift along the whole fan reaches `w`.
  obtain ⟨d, hd, hd_none, hd_yl⟩ := ht.exists_shift hm hxy₀ hc₀ hnone
  have hK₁ := hd.reachable_kempeGraph ha hz hcz hylx
    (reachable_kempeGraph_of_not_edgeColorableWith hcol hd_none (hd.mem_missingColors_self ha)
      hd_yl)
  rw [(Equiv.symm_apply_eq _).2 (List.formPerm_apply_lt_getElem l ht.1 j (by omega)).symm] at hK₁
  -- The Kempe chain from `w` after the shift along `y₀, …, w` reaches `z`, and then `x`.
  have hpre : y₀ :: t.take j = l.take (j + 1) := List.take_succ_cons.symm
  have hlast : (y₀ :: t.take j).getLast (List.cons_ne_nil _ _) = w := by
    simp only [hpre, List.getLast_take, List.getElem?_eq_getElem (by omega : j < l.length),
      Nat.add_sub_cancel, Option.getD_some, w]
  have hzpre : l[j + 1] ∉ y₀ :: t.take j := by
    rw [hpre, List.mem_take_iff_getElem]
    rintro ⟨i, hi, h⟩
    have := (ht.1.getElem_inj_iff).1 h
    omega
  obtain ⟨d', hd', hd'_none, hd'_w⟩ := (ht.take j).exists_shift hm hxy₀ hc₀ hnone
  rw [hlast, hmw] at hd'_w
  rw [hlast] at hd'_none
  have hK₂ := hd'.reachable_kempeGraph ha hz hcz hwx
    (reachable_kempeGraph_of_not_edgeColorableWith hcol hd'_none (hd'.mem_missingColors_self ha)
      hd'_w)
  rw [(Equiv.symm_apply_eq _).2 (List.formPerm_apply_of_notMem hzpre).symm] at hK₂
  have hK₃ := hK₂.trans (kempeGraph_adj.2 ⟨hz, Or.inl hcz⟩).symm.reachable
  rcases eq_or_eq_of_reachable_kempeGraph c hwx.symm (Or.inr ha) (Or.inl (hmw ▸ hm w))
      (Or.inl (hm yl)) hK₃.symm (hK₃.symm.trans hK₁.symm) with h | h
  exacts [hylx h, hwyl h.symm]

/-- A fan can be extended by one vertex, if `G` has no edge-colouring by `α`. Otherwise the colour
`m y_l` missing at the last vertex `y_l` is missing at `x` too, and colours `x y_l` after the shift
along the fan, or it is the colour of an edge `x z` with `z` on the fan, which
`SimpleGraph.EdgeColoring.IsFan.false_of_mem` rules out. -/
private theorem IsFan.exists_isFan_append {t : List V} (ht : IsFan c x y₀ m t)
    (hcol : ¬ G.EdgeColorableWith α) (hm : ∀ v, some (m v) ∈ missingColors c v)
    (hxy₀ : G.Adj x y₀) (hc₀ : c ⟨s(x, y₀), hxy₀⟩ = none)
    (hnone : ∀ e : G.edgeSet, c e = none → (e : Sym2 V) = s(x, y₀)) {a : α}
    (ha : some a ∈ missingColors c x) : ∃ z, IsFan c x y₀ m (t ++ [z]) := by
  classical
  by_cases hB : ∃ z, ∃ hz : G.Adj x z,
      c ⟨s(x, z), hz⟩ = some (m ((y₀ :: t).getLast (List.cons_ne_nil y₀ t)))
  · obtain ⟨z, hz, hcz⟩ := hB
    by_cases hzl : z ∈ y₀ :: t
    · exact (ht.false_of_mem hcol hm hxy₀ hc₀ hnone ha hzl hz hcz).elim
    refine ⟨z, ?_, fun v hv ↦ ?_, ?_⟩
    · rw [← List.cons_append, List.nodup_append]
      simp only [List.nodup_singleton, List.mem_singleton, true_and, ht.1]
      rintro v hv _ rfl rfl
      exact hzl hv
    · rw [← List.cons_append, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      exacts [ht.2.1 v hv, hz]
    · rw [← List.cons_append, List.isChain_append]
      refine ⟨ht.2.2, List.isChain_singleton z, fun v hv v' hv' h ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y₀ t), Option.mem_some_iff] at hv
      rw [List.head?_cons, Option.mem_some_iff] at hv'
      subst hv hv'
      exact hcz
  · push Not at hB
    obtain ⟨d, hd, hd_none, hd_yl⟩ := ht.exists_shift hm hxy₀ hc₀ hnone
    refine (hcol (edgeColorableWith_of_mem_missingColors_both hd_none
      (hd.mem_missingColors_self (mem_missingColors.2 fun e hxe he ↦ ?_)) hd_yl)).elim
    obtain ⟨e, he'⟩ := e
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxe
    exact hB z he' he

end Fan

/-- If the only uncoloured edge of an edge-colouring `c` by `Option α` is `s(x, y₀)`, and every
vertex has fewer neighbours than there are colours in `α`, then `G` is edge-colourable by `α`:
otherwise fans at `x` could be extended forever, but their vertices are distinct. -/
private theorem edgeColorableWith_of_eq_none [Finite V] [Finite α]
    (hdeg : ∀ v, (G.neighborSet v).ncard < Nat.card α) (c : G.EdgeColoring (Option α))
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hc₀ : c ⟨s(x, y₀), hxy₀⟩ = none)
    (hnone : ∀ e : G.edgeSet, c e = none → (e : Sym2 V) = s(x, y₀)) : G.EdgeColorableWith α := by
  classical
  have := Fintype.ofFinite V
  by_contra hcol
  choose m hm using fun v ↦ exists_some_mem_missingColors c (hdeg v)
  obtain ⟨a, ha⟩ := exists_some_mem_missingColors c (hdeg x)
  have hlong : ∀ n, ∃ t, IsFan c x y₀ m t ∧ n ≤ t.length := by
    intro n
    induction n with
    | zero => exact ⟨[], isFan_nil hxy₀, le_rfl⟩
    | succ n ih =>
      obtain ⟨t, ht, hn⟩ := ih
      obtain ⟨z, hz⟩ := ht.exists_isFan_append hcol hm hxy₀ hc₀ hnone ha
      exact ⟨t ++ [z], hz, by simp only [List.length_append, List.length_singleton]; omega⟩
  obtain ⟨t, ht, hn⟩ := hlong (Fintype.card V)
  have := ht.1.length_le_card
  simp only [List.length_cons] at this
  omega

end EdgeColoring

open EdgeColoring in
/-- With more colours than neighbours of each vertex, a graph on a finite vertex type is
edge-colourable: by induction on the number of edges, colour all edges but one and complete the
colouring. -/
private theorem edgeColorableWith_of_forall_ncard_lt [Finite V] [Finite α] (G : SimpleGraph V)
    (hdeg : ∀ v, (G.neighborSet v).ncard < Nat.card α) : G.EdgeColorableWith α := by
  induction hn : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hG : G.edgeSet = ∅
  · have : IsEmpty G.edgeSet := Set.isEmpty_coe_sort.2 hG
    exact ⟨EdgeColoring.mk isEmptyElim fun e ↦ isEmptyElim e⟩
  obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.1 hG
  induction e using Sym2.ind with
  | _ x y₀ =>
  have hlt : (G.deleteEdges {s(x, y₀)}).edgeSet.ncard < n := by
    rw [edgeSet_deleteEdges, ← hn]
    exact Set.ncard_sdiff_singleton_lt_of_mem he
  obtain ⟨c₀⟩ := ih _ hlt (G.deleteEdges {s(x, y₀)})
    (fun v ↦ (Set.ncard_le_ncard (fun w hw ↦ G.deleteEdges_le _ hw)).trans_lt (hdeg v)) rfl
  let c₁ : (G.deleteEdges {s(x, y₀)}).EdgeColoring (Option α) :=
    EdgeColoring.mk (fun e ↦ some (c₀ e)) fun _ _ _ hef he hf h ↦
      ne_of_mem c₀ hef he hf (Option.some_injective _ h)
  have hmiss : ∀ v, none ∈ missingColors c₁ v := fun v ↦
    mem_missingColors.2 fun e _ ↦ by simp [c₁]
  refine edgeColorableWith_of_eq_none hdeg (extendOfMissing c₁ (hmiss x) (hmiss y₀)) he
    (extendOfMissing_apply_self _ _ _ he) fun e he' ↦ ?_
  by_contra hne
  rw [extendOfMissing_apply_of_ne _ _ _ _ hne] at he'
  simp [c₁] at he'

/-- **Vizing's theorem**, general form: a graph on a finite vertex type in which every vertex has
fewer neighbours than there are colours is edge-colourable by those colours. -/
theorem edgeColorableWith_of_forall_degree_lt [Finite V] [G.LocallyFinite] [Fintype α]
    (h : ∀ v, G.degree v < Fintype.card α) : G.EdgeColorableWith α :=
  edgeColorableWith_of_forall_ncard_lt G fun v ↦ by
    rw [ncard_neighborSet, Nat.card_eq_fintype_card]
    exact h v

/-- **Vizing's theorem**: a finite graph is edge-colourable by one colour more than its maximum
degree. -/
theorem edgeColorable_maxDegree_add_one [Fintype V] [DecidableRel G.Adj] :
    G.EdgeColorable (G.maxDegree + 1) :=
  edgeColorableWith_of_forall_degree_lt fun v ↦ by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (G.degree_le_maxDegree v)

/-- **Vizing's theorem**: the chromatic index of a finite graph is at most one more than its
maximum degree. With `SimpleGraph.maxDegree_le_chromaticIndex`, `Δ ≤ χ' ≤ Δ + 1`. -/
theorem chromaticIndex_le_maxDegree_add_one [Fintype V] [DecidableRel G.Adj] :
    G.chromaticIndex ≤ G.maxDegree + 1 := by
  have := (chromaticIndex_le_iff_edgeColorable G).2 (edgeColorable_maxDegree_add_one (G := G))
  exact_mod_cast this

end SimpleGraph
