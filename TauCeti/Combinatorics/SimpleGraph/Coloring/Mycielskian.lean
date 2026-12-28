/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Mycielski's construction

The Mycielskian of a graph `G` on `V` is the graph `G.mycielskian` on `V ⊕ V ⊕ Unit` whose
vertices are the vertices `inl v` of `G`, a *shadow* `inr (inl v)` of each of them and an *apex*
`inr (inr ())`. The vertices of `G` keep their edges, the shadow of `v` is joined to the
neighbours of `v` in `G`, and the apex is joined to every shadow; there are no other edges.

The Mycielskian raises the chromatic number by exactly one, `χ(G.mycielskian) = χ(G) + 1` in
`ℕ∞`, while for `n ≥ 3` it has a clique on `n` vertices only when `G` has one. Iterating from
a single edge therefore gives a finite triangle-free graph of each chromatic number `k ≥ 2`,
with the five-cycle and the Grötzsch graph as the first two iterates. The empty graph and
the one-vertex graph supply the cases `k = 0` and `k = 1`.
For finite graphs each step sends the vertex and edge counts `(n, m)` to `(2n + 1, 3m + n)`.

## Main definitions

* `SimpleGraph.mycielskian`: the Mycielskian of a graph.

## Main results

* `SimpleGraph.card_edgeFinset_mycielskian`: a graph on `n` vertices with `m` edges has a
  Mycielskian with `3m + n` edges.
* `SimpleGraph.colorable_mycielskian_add_one_iff`: `G.mycielskian` is colourable with `n + 1`
  colours exactly when `G` is colourable with `n` colours.
* `SimpleGraph.chromaticNumber_mycielskian`: `χ(G.mycielskian) = χ(G) + 1`.
* `SimpleGraph.cliqueFree_mycielskian_iff`: for `n ≥ 3`, `G.mycielskian` has no clique on `n`
  vertices exactly when `G` has none.
* `TauCeti.mycielskianTopTwoIsoCycleGraphFive`: the Mycielskian of `K₂` is the five-cycle.
* `TauCeti.card_edgeFinset_mycielskian_cycleGraph_five` and
  `TauCeti.chromaticNumber_mycielskian_cycleGraph_five`: the Grötzsch graph has `20` edges
  and chromatic number `4`.
* `TauCeti.exists_cliqueFree_three_chromaticNumber_eq`: Mycielski's theorem, that for every
  `k` some triangle-free graph on finitely many vertices has chromatic number `k`.
* `TauCeti.exists_cliqueFree_three_chromaticNumber_eq_of_two_le`: for `k ≥ 2` there is such
  a graph on exactly `3 · 2^(k − 2) − 1` vertices.

## References

* J. Mycielski, *Sur le coloriage des graphs*, Colloq. Math. 3 (1955), 161–162.
* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, Theorem 8.7 and its proof.
-/

public section

namespace SimpleGraph

variable {V α : Type*} {G : SimpleGraph V} {n : ℕ}

/-- The Mycielskian of `G`, on `V ⊕ V ⊕ Unit`: the vertices `inl v` carry a copy of `G`, the
shadow `inr (inl v)` of `v` is joined to every `inl w` with `w` adjacent to `v` in `G`, and the
apex `inr (inr ())` is joined to every shadow. -/
def mycielskian (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inl v, .inr (.inl w) => G.Adj v w
    | .inr (.inl v), .inl w => G.Adj v w
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm := ⟨by rintro (v | v | u) (w | w | u') h <;> first | exact h.symm | trivial⟩
  loopless := ⟨by rintro (v | v | u) h <;> first | exact G.loopless.irrefl v h | exact h⟩

/-- Adjacency in the Mycielskian, for arbitrary vertices. -/
theorem mycielskian_adj_def (x y : V ⊕ V ⊕ Unit) :
    G.mycielskian.Adj x y ↔ match x, y with
      | .inl v, .inl w | .inl v, .inr (.inl w) | .inr (.inl v), .inl w => G.Adj v w
      | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False :=
  Iff.rfl

instance [DecidableRel G.Adj] : DecidableRel G.mycielskian.Adj := by
  rintro (x | x | x) (y | y | y) <;>
    exact decidable_of_iff _ (mycielskian_adj_def (G := G) _ _).symm

@[simp, grind =]
theorem mycielskian_adj_inl_inl {v w : V} :
    G.mycielskian.Adj (.inl v) (.inl w) ↔ G.Adj v w :=
  Iff.rfl

@[simp, grind =]
theorem mycielskian_adj_inl_inr_inl {v w : V} :
    G.mycielskian.Adj (.inl v) (.inr (.inl w)) ↔ G.Adj v w :=
  Iff.rfl

@[simp, grind =]
theorem mycielskian_adj_inr_inl_inl {v w : V} :
    G.mycielskian.Adj (.inr (.inl v)) (.inl w) ↔ G.Adj v w :=
  Iff.rfl

@[simp, grind .]
theorem mycielskian_adj_inr_inl_inr_inr {v : V} {u : Unit} :
    G.mycielskian.Adj (.inr (.inl v)) (.inr (.inr u)) :=
  trivial

@[simp, grind .]
theorem mycielskian_adj_inr_inr_inr_inl {u : Unit} {v : V} :
    G.mycielskian.Adj (.inr (.inr u)) (.inr (.inl v)) :=
  trivial

@[simp, grind .]
theorem not_mycielskian_adj_inl_inr_inr {v : V} {u : Unit} :
    ¬G.mycielskian.Adj (.inl v) (.inr (.inr u)) :=
  id

@[simp, grind .]
theorem not_mycielskian_adj_inr_inr_inl {u : Unit} {v : V} :
    ¬G.mycielskian.Adj (.inr (.inr u)) (.inl v) :=
  id

/-- Two shadows are never adjacent. -/
@[simp, grind .]
theorem not_mycielskian_adj_inr_inl_inr_inl {v w : V} :
    ¬G.mycielskian.Adj (.inr (.inl v)) (.inr (.inl w)) :=
  id

/-- Restricting the Mycielskian to the original vertices recovers `G`. -/
@[simp]
theorem comap_inl_mycielskian : G.mycielskian.comap Sum.inl = G := by
  ext
  simp only [comap_adj, mycielskian_adj_inl_inl]

/-- The embedding of `G` into its Mycielskian, onto the vertices `inl v`. -/
def Embedding.mycielskianInl : G ↪g G.mycielskian :=
  Embedding.comap Function.Embedding.inl G.mycielskian

@[simp]
theorem Embedding.mycielskianInl_apply (v : V) :
    (Embedding.mycielskianInl : G ↪g G.mycielskian) v = .inl v :=
  (rfl)

/-- The Mycielskian has no edges exactly when `V` is empty: otherwise any shadow is joined to the
apex. -/
@[simp]
theorem mycielskian_eq_bot_iff : G.mycielskian = ⊥ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun _ ↦ ?_⟩
  · simpa [h] using (mycielskian_adj_inr_inl_inr_inr (G := G) (v := v) (u := ()))
  · ext (x | x | x) (y | y | y) <;> first | exact isEmptyElim x | exact isEmptyElim y | simp

open Finset in
/-- Each edge of a finite graph gives three edges in its Mycielskian, and each vertex gives
one edge from its shadow to the apex. -/
@[simp]
theorem card_edgeFinset_mycielskian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    #G.mycielskian.edgeFinset = 3 * #G.edgeFinset + Fintype.card V := by
  suffices 2 * #G.mycielskian.edgeFinset = 3 * (2 * #G.edgeFinset) + 2 * Fintype.card V by
    omega
  -- Three blocks copy the ordered edges of G. The two shadow–apex blocks each contribute |V|.
  simp only [two_mul_card_edgeFinset, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [sum_add_distrib]
  omega

/-! ### Colourings -/

/-- A colouring of `G` by `α` extends to a colouring of `G.mycielskian` by `Option α`: each
shadow gets the colour of its vertex and the apex the new colour `none`. -/
def Coloring.mycielskian (C : G.Coloring α) : G.mycielskian.Coloring (Option α) :=
  Coloring.mk (Sum.elim (some ∘ C) (Sum.elim (some ∘ C) fun _ ↦ none)) <| by
    rintro (v | v | u) (w | w | u') h <;> simp_all [C.valid]

@[simp]
theorem Coloring.mycielskian_apply (C : G.Coloring α) (x : V ⊕ V ⊕ Unit) :
    C.mycielskian x = Sum.elim (some ∘ C) (Sum.elim (some ∘ C) fun _ ↦ none) x := by
  rfl

open scoped Classical in
/-- A colouring of `G` avoiding the apex colour, obtained from a colouring of `G.mycielskian`
by replacing each occurrence of the apex colour with the corresponding shadow's colour. -/
noncomputable def Coloring.ofMycielskian (C : G.mycielskian.Coloring α) :
    G.Coloring {a // a ≠ C (.inr (.inr ()))} :=
  Coloring.mk
    (fun v ↦ if h : C (.inl v) = C (.inr (.inr ())) then
      ⟨C (.inr (.inl v)), C.valid mycielskian_adj_inr_inl_inr_inr⟩ else ⟨C (.inl v), h⟩) <| by
    intro v w h
    have hvw : C (.inl v) ≠ C (.inl w) := C.valid (mycielskian_adj_inl_inl.2 h)
    split_ifs with hv hw hw <;> simp only [ne_eq, Subtype.mk.injEq]
    · exact absurd (hv.trans hw.symm) hvw
    · exact C.valid (mycielskian_adj_inr_inl_inl.2 h)
    · exact C.valid (mycielskian_adj_inl_inr_inl.2 h)
    · exact hvw

open scoped Classical in
@[simp]
theorem Coloring.ofMycielskian_apply (C : G.mycielskian.Coloring α) (v : V) :
    (C.ofMycielskian v : α) =
      if C (.inl v) = C (.inr (.inr ())) then C (.inr (.inl v)) else C (.inl v) := by
  dsimp [Coloring.ofMycielskian, Coloring.mk]
  split_ifs <;> rfl

/-- If `G` is colourable with `n` colours, its Mycielskian is colourable with `n + 1`. -/
theorem Colorable.mycielskian (h : G.Colorable n) : G.mycielskian.Colorable (n + 1) := by
  simpa using h.some.mycielskian.colorable

/-- If the Mycielskian of `G` is colourable with `n + 1` colours, then `G` is colourable with
`n`. -/
theorem Colorable.of_mycielskian (h : G.mycielskian.Colorable (n + 1)) : G.Colorable n := by
  simpa [Fintype.card_subtype_compl] using h.some.ofMycielskian.colorable

/-- The Mycielskian of `G` is colourable with `n + 1` colours exactly when `G` is colourable with
`n` colours. -/
@[simp]
theorem colorable_mycielskian_add_one_iff :
    G.mycielskian.Colorable (n + 1) ↔ G.Colorable n :=
  ⟨.of_mycielskian, .mycielskian⟩

/-- The Mycielskian raises the chromatic number by exactly one. No finiteness is assumed: if `G`
is not colourable with finitely many colours, both sides are `⊤`. -/
@[simp]
theorem chromaticNumber_mycielskian :
    G.mycielskian.chromaticNumber = G.chromaticNumber + 1 := by
  have h (n : ℕ) : G.mycielskian.chromaticNumber ≤ (n : ℕ∞) ↔
      G.chromaticNumber + 1 ≤ (n : ℕ∞) := by
    rw [chromaticNumber_le_iff_colorable]
    cases n with
    | zero => simp
    | succ n =>
      rw [colorable_mycielskian_add_one_iff, ← chromaticNumber_le_iff_colorable]
      simp [ENat.add_le_add_iff_right ENat.one_ne_top]
  exact WithTop.eq_of_forall_le_coe_iff h

/-! ### Cliques -/

/-- The apex lies on no triangle: its neighbours are shadows, and no two shadows are adjacent. -/
private theorem ne_apex_of_adj_of_adj_of_adj {x y z : V ⊕ V ⊕ Unit}
    (hxy : G.mycielskian.Adj x y) (hxz : G.mycielskian.Adj x z) (hyz : G.mycielskian.Adj y z) :
    x ≠ .inr (.inr ()) := by
  rintro rfl
  rcases y with y | y | y <;> rcases z with z | z | z <;> simp_all

/-- Folding each shadow onto its vertex, with the apex sent to `v₀`. Away from the apex it maps
edges of `G.mycielskian` to edges of `G`. -/
private def foldMycielskian (v₀ : V) : V ⊕ V ⊕ Unit → V :=
  Sum.elim id (Sum.elim id fun _ ↦ v₀)

private theorem adj_foldMycielskian {v₀ : V} {x y : V ⊕ V ⊕ Unit}
    (h : G.mycielskian.Adj x y) (hx : x ≠ .inr (.inr ())) (hy : y ≠ .inr (.inr ())) :
    G.Adj (foldMycielskian v₀ x) (foldMycielskian v₀ y) := by
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp_all [foldMycielskian]

/-- For `n ≥ 3`, the Mycielskian of `G` has no clique on `n` vertices exactly when `G` has none. -/
@[simp]
theorem cliqueFree_mycielskian_iff (hn : 3 ≤ n) :
    G.mycielskian.CliqueFree n ↔ G.CliqueFree n := by
  refine ⟨fun h ↦ h.comap Embedding.mycielskianInl.isContained, fun hG ↦ ?_⟩
  contrapose hG
  rw [not_cliqueFree_iff_top_isContained] at hG ⊢
  obtain ⟨f⟩ := hG
  have hne (i : Fin n) : f i ≠ .inr (.inr ()) := by
    obtain ⟨j, hji, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    exact ne_apex_of_adj_of_adj_of_adj (f.toHom.map_adj ((top_adj _ _).2 hji.symm))
      (f.toHom.map_adj ((top_adj _ _).2 hki.symm))
      (f.toHom.map_adj ((top_adj _ _).2 hkj.symm))
  obtain ⟨v₀⟩ : Nonempty V := by
    rcases hx : f ⟨0, by omega⟩ with v | v | ⟨⟨⟩⟩
    exacts [⟨v⟩, ⟨v⟩, absurd hx (hne _)]
  let g : completeGraph (Fin n) →g G :=
    ⟨foldMycielskian v₀ ∘ f, fun h ↦ adj_foldMycielskian (f.toHom.map_adj h) (hne _) (hne _)⟩
  exact (g.toCopy g.injective_of_top_hom).isContained

end SimpleGraph

namespace TauCeti

open SimpleGraph

/-! ### The five-cycle and the Grötzsch graph -/

/-- The Mycielskian of `K₂` is the five-cycle. In cyclic order the vertices are the two original
vertices, the shadow of `0`, the apex and the shadow of `1`. -/
def mycielskianTopTwoIsoCycleGraphFive :
    (⊤ : SimpleGraph (Fin 2)).mycielskian ≃g cycleGraph 5 where
  -- Insert the apex between the shadows, then put the originals first.
  toEquiv := (Equiv.sumCongr (Equiv.refl (Fin 2))
    ((Equiv.optionEquivSumPUnit (Fin 2)).symm.trans (finSuccEquiv' (1 : Fin 3)).symm)).trans
      finSumFinEquiv
  map_rel_iff' := by decide

-- Keep the full tables as explicit rewrites so that simp can cancel the isomorphism with
-- its inverse on variables. The simp rules below evaluate it on concrete vertices.
/-- The positions of the original vertices, shadows and apex on the five-cycle. -/
theorem mycielskianTopTwoIsoCycleGraphFive_apply (x : Fin 2 ⊕ Fin 2 ⊕ Unit) :
    mycielskianTopTwoIsoCycleGraphFive x = Sum.elim ![0, 1] (Sum.elim ![2, 4] fun _ ↦ 3) x := by
  decide +revert

/-- The vertices of the Mycielskian in cyclic order. -/
theorem mycielskianTopTwoIsoCycleGraphFive_symm_apply (i : Fin 5) :
    mycielskianTopTwoIsoCycleGraphFive.symm i =
      ![.inl 0, .inl 1, .inr (.inl 0), .inr (.inr ()), .inr (.inl 1)] i := by
  decide +revert

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_apply_inl_zero :
    mycielskianTopTwoIsoCycleGraphFive (.inl 0) = 0 := by
  simp [mycielskianTopTwoIsoCycleGraphFive_apply]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_apply_inl_one :
    mycielskianTopTwoIsoCycleGraphFive (.inl 1) = 1 := by
  simp [mycielskianTopTwoIsoCycleGraphFive_apply]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_apply_inr_inl_zero :
    mycielskianTopTwoIsoCycleGraphFive (.inr (.inl 0)) = 2 := by
  simp [mycielskianTopTwoIsoCycleGraphFive_apply]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_apply_inr_inr :
    mycielskianTopTwoIsoCycleGraphFive (.inr (.inr ())) = 3 := by
  simp [mycielskianTopTwoIsoCycleGraphFive_apply]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_apply_inr_inl_one :
    mycielskianTopTwoIsoCycleGraphFive (.inr (.inl 1)) = 4 := by
  simp [mycielskianTopTwoIsoCycleGraphFive_apply]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_symm_apply_zero :
    mycielskianTopTwoIsoCycleGraphFive.symm 0 = .inl 0 := by
  simp [RelIso.symm_apply_eq]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_symm_apply_one :
    mycielskianTopTwoIsoCycleGraphFive.symm 1 = .inl 1 := by
  simp [RelIso.symm_apply_eq]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_symm_apply_two :
    mycielskianTopTwoIsoCycleGraphFive.symm 2 = .inr (.inl 0) := by
  simp [RelIso.symm_apply_eq]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_symm_apply_three :
    mycielskianTopTwoIsoCycleGraphFive.symm 3 = .inr (.inr ()) := by
  simp [RelIso.symm_apply_eq]

@[simp] theorem mycielskianTopTwoIsoCycleGraphFive_symm_apply_four :
    mycielskianTopTwoIsoCycleGraphFive.symm 4 = .inr (.inl 1) := by
  simp [RelIso.symm_apply_eq]

open Finset in
/-- The Grötzsch graph, the Mycielskian of the five-cycle, has twenty edges. -/
theorem card_edgeFinset_mycielskian_cycleGraph_five :
    #(cycleGraph 5).mycielskian.edgeFinset = 20 := by
  rw [card_edgeFinset_mycielskian, ← mycielskianTopTwoIsoCycleGraphFive.card_edgeFinset_eq,
    card_edgeFinset_mycielskian, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- The Grötzsch graph has chromatic number four. -/
theorem chromaticNumber_mycielskian_cycleGraph_five :
    (cycleGraph 5).mycielskian.chromaticNumber = 4 := by
  rw [chromaticNumber_mycielskian, chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)]
  decide

/-! ### Triangle-free graphs of every chromatic number -/

/-- For `k ≥ 2`, there is a triangle-free graph with chromatic number `k` on exactly
`3 · 2^(k − 2) − 1` vertices, the order of the `(k − 2)`-fold Mycielskian of `K₂`. -/
theorem exists_cliqueFree_three_chromaticNumber_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ H : SimpleGraph (Fin (3 * 2 ^ (k - 2) - 1)), H.CliqueFree 3 ∧ H.chromaticNumber = k := by
  -- Count the vertices plus one, so that each step simply doubles the count.
  suffices ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V + 1 = 3 * 2 ^ (k - 2) ∧ G.CliqueFree 3 ∧ G.chromaticNumber = k by
    obtain ⟨V, _, G, hV, hG, hχ⟩ := this
    have hc := Nat.eq_sub_of_add_eq hV
    let e := G.overFinIso hc
    exact ⟨G.overFin hc, hG.comap e.symm.isContained, (chromaticNumber_congr e).symm.trans hχ⟩
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨Fin 2, inferInstance, ⊤, by simp, cliqueFree_of_card_lt ?_, ?_⟩
    · simp
    · simp [chromaticNumber_top]
  | succ k hk ih =>
    obtain ⟨V, _, G, hV, hG, hχ⟩ := ih
    refine ⟨V ⊕ V ⊕ Unit, inferInstance, G.mycielskian, ?_,
      (cliqueFree_mycielskian_iff le_rfl).2 hG, ?_⟩
    · simp only [Nat.succ_sub hk, pow_succ, Fintype.card_sum, Fintype.card_unit]
      omega
    · rw [chromaticNumber_mycielskian, hχ, Nat.cast_add_one]

/-- Mycielski's theorem: for every `k : ℕ` there is a graph on `Fin n`, for some `n`, with no
triangle and chromatic number `k`. -/
theorem exists_cliqueFree_three_chromaticNumber_eq (k : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree 3 ∧ H.chromaticNumber = k :=
  match k with
  | 0 => ⟨0, ⊥, cliqueFree_bot (by decide), chromaticNumber_eq_zero_of_isEmpty⟩
  | 1 => ⟨1, ⊥, cliqueFree_bot (by decide), chromaticNumber_bot⟩
  | k + 2 => ⟨_, exists_cliqueFree_three_chromaticNumber_eq_of_two_le (Nat.le_add_left 2 k)⟩

end TauCeti
