/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Order.Disjoint

/-!
# Graph minors

A *minor model* of a simple graph `H` in a simple graph `G` assigns to every vertex `w` of `H` a
*branch set* `B_w` of vertices of `G`, such that the branch sets are pairwise disjoint, each
induces a connected (in particular nonempty) subgraph of `G`, and adjacent vertices of `H` have
branch sets joined by an edge of `G`. The graph `H` is a *minor* of `G`, written `G.IsMinor H`,
when such a model exists. On finite graphs this is the usual notion of a graph obtained from `G`
by deleting edges, deleting isolated vertices and contracting edges (A. E. Brouwer and
W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Section 7.2), as proved in
`TauCeti.Combinatorics.SimpleGraph.Minor.Steps`.

Only `IsMinor.finite` and `IsMinor.card_le` assume a finite vertex type. The degree formulation
of the `K_{1,3}` criterion assumes local finiteness.

## Main definitions

* `SimpleGraph.MinorModel G H`: a minor model of `H` in `G`, by branch sets.
* `SimpleGraph.IsMinor G H`: `H` is a minor of `G`.
* `SimpleGraph.MinorModel.ofInjective`: the model by singletons of an injective homomorphism.
* `SimpleGraph.MinorModel.trans`: the composition of two minor models.

## Main statements

* `SimpleGraph.MinorModel.connected_induce_biUnion`: the union of the branch sets over a set of
  vertices inducing a connected subgraph of `H` induces a connected subgraph of `G`.
* `SimpleGraph.IsMinor.of_injective`, `SimpleGraph.IsContained.isMinor`: an injective
  homomorphism `H →g G`, in particular a copy of `H` in `G`, makes `H` a minor of `G`.
* `SimpleGraph.MinorModel.isContained`: conversely, a minor model whose branch sets have at most
  one vertex each gives a copy of `H` in `G`.
* `SimpleGraph.IsMinor.refl`, `SimpleGraph.IsMinor.trans`: being a minor is reflexive and
  transitive.
* `SimpleGraph.IsMinor.of_top`: a graph with a complete minor has every graph on at most as many
  vertices as a minor.
* `SimpleGraph.IsMinor.top_fin_succ`: a `K_t` minor in the neighbourhood of a disjoint connected set
  gives a `K_{t+1}` minor.
* `SimpleGraph.IsMinor.card_le`: a minor of a finite graph has at most as many vertices.
* `SimpleGraph.isMinor_top_fin_three_iff_not_isAcyclic`: `K₃` is a minor of `G` if and only if
  `G` has a cycle.
* `SimpleGraph.isMinor_completeBipartiteGraph_fin_one_fin_three_iff` characterizes
  `K_{1,3}` minors by the existence of a vertex with at least three neighbours.
  `SimpleGraph.isMinor_completeBipartiteGraph_fin_one_fin_three_iff_exists_three_le_degree`
  gives the degree formulation for locally finite graphs.
-/

public section

namespace SimpleGraph

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- A **minor model** of `H` in `G`: disjoint connected (so nonempty) branch sets, one for each
vertex of `H`, with an edge of `G` between the branch sets of adjacent vertices of `H`. -/
@[ext]
structure MinorModel (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The branch set of a vertex of `H`. -/
  branch : W → Set V
  /-- The branch sets are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint branch)
  /-- Each branch set induces a connected subgraph. -/
  connected : ∀ w, (G.induce (branch w)).Connected
  /-- The branch sets of adjacent vertices are joined by an edge. -/
  exists_adj : ∀ w w', H.Adj w w' → ∃ x ∈ branch w, ∃ y ∈ branch w', G.Adj x y

/-- `G.IsMinor H` says that `H` is a minor of `G`: it has a minor model in `G`. -/
def IsMinor (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (MinorModel G H)

/-- `H` is a minor of `G` exactly when there is a minor model of `H` in `G`. -/
theorem isMinor_iff_nonempty : G.IsMinor H ↔ Nonempty (G.MinorModel H) :=
  .rfl

namespace MinorModel

/-- A minor model makes `H` a minor of `G`. -/
theorem isMinor (M : G.MinorModel H) : G.IsMinor H :=
  ⟨M⟩

/-- Branch sets are nonempty. -/
@[simp] theorem nonempty_branch (M : G.MinorModel H) (w : W) : (M.branch w).Nonempty :=
  Set.nonempty_coe_sort.1 (M.connected w).nonempty

/-- A vertex of `G` lies in the branch set of at most one vertex of `H`. -/
theorem eq_of_mem_branch (M : G.MinorModel H) {w w' : W} {x : V} (hx : x ∈ M.branch w)
    (hx' : x ∈ M.branch w') : w = w' := by
  by_contra h
  exact Set.disjoint_left.1 (M.pairwise_disjoint h) hx hx'

/-- The vertices of a set inducing a connected subgraph of `H` have branch sets whose union
induces a connected subgraph of `G`. -/
theorem connected_induce_biUnion (M : G.MinorModel H) {s : Set W}
    (hs : (H.induce s).Connected) : (G.induce (⋃ w ∈ s, M.branch w)).Connected := by
  set T := ⋃ w ∈ s, M.branch w
  have hsub : ∀ w ∈ s, M.branch w ⊆ T := fun w hw ↦ Set.subset_biUnion_of_mem (u := M.branch) hw
  -- two vertices of one branch set are joined inside `T`
  have hin : ∀ (w : s) x (hx : x ∈ M.branch w) y (hy : y ∈ M.branch w),
      (G.induce T).Reachable ⟨x, hsub w w.prop hx⟩ ⟨y, hsub w w.prop hy⟩ := fun w x hx y hy ↦
    ((M.connected w).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (induceHomOfLE G (hsub w w.prop)).toHom
  obtain ⟨w₀⟩ := hs.nonempty
  obtain ⟨x₀, hx₀⟩ := M.nonempty_branch w₀
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x₀, hsub w₀ w₀.prop hx₀⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.1 hy
  refine (hs.preconnected w₀ ⟨w, hw⟩).imp_of_adj
    (p := fun u : s ↦ ∀ z (hz : z ∈ M.branch u),
      (G.induce T).Reachable ⟨x₀, hsub w₀ w₀.prop hx₀⟩ ⟨z, hsub u u.prop hz⟩)
    ?_ (hin w₀ x₀ hx₀) y hyw
  intro u v huv h z hz
  obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj _ _ (induce_adj.1 huv)
  have hadj : (G.induce T).Adj ⟨a, hsub u u.prop ha⟩ ⟨b, hsub v v.prop hb⟩ :=
    induce_adj.2 hab
  exact (h a ha).trans (hadj.reachable.trans (hin v b hb z hz))

/-- The minor model of an injective homomorphism `f : H →g G`: the branch set of `w` is the
singleton `{f w}`. -/
def ofInjective (f : H →g G) (hf : Function.Injective f) : G.MinorModel H where
  branch w := {f w}
  pairwise_disjoint _ _ h := Set.disjoint_singleton.2 (hf.ne h)
  connected w := by
    rw [induce_singleton_eq_top]
    exact connected_top
  exists_adj w w' h := ⟨f w, rfl, f w', rfl, f.map_adj h⟩

@[simp]
theorem ofInjective_branch (f : H →g G) (hf : Function.Injective f) (w : W) :
    (ofInjective f hf).branch w = {f w} :=
  (rfl)

/-- The composition of a minor model of `H` in `G` with a minor model of `K` in `H`: the branch
set of `u` is the union of the branch sets in `G` of the vertices in the branch set of `u`
in `H`. -/
def trans (M₁ : G.MinorModel H) (M₂ : H.MinorModel K) : G.MinorModel K where
  branch u := ⋃ w ∈ M₂.branch u, M₁.branch w
  pairwise_disjoint u u' huu' := by
    simp only [Function.onFun, Set.disjoint_iUnion₂_left, Set.disjoint_iUnion₂_right]
    intro w' hw' w hw
    exact M₁.pairwise_disjoint fun hww' ↦ huu' (M₂.eq_of_mem_branch hw (by rwa [hww']))
  connected u := M₁.connected_induce_biUnion (M₂.connected u)
  exists_adj u u' h := by
    obtain ⟨w, hw, w', hw', hww'⟩ := M₂.exists_adj u u' h
    obtain ⟨x, hx, y, hy, hxy⟩ := M₁.exists_adj w w' hww'
    exact ⟨x, Set.mem_biUnion hw hx, y, Set.mem_biUnion hw' hy, hxy⟩

@[simp]
theorem trans_branch (M₁ : G.MinorModel H) (M₂ : H.MinorModel K) (u : U) :
    (M₁.trans M₂).branch u = ⋃ w ∈ M₂.branch u, M₁.branch w :=
  (rfl)

end MinorModel

/-- **Subgraphs are minors**: an injective homomorphism `H →g G` makes `H` a minor of `G`; in
particular subgraphs of `G` and graphs isomorphic to `G` are minors of `G`. -/
theorem IsMinor.of_injective (f : H →g G) (hf : Function.Injective f) : G.IsMinor H :=
  (MinorModel.ofInjective f hf).isMinor

/-- A graph contained in `G` is a minor of `G`. -/
theorem IsContained.isMinor (h : H ⊑ G) : G.IsMinor H :=
  let ⟨f⟩ := h
  IsMinor.of_injective f.toHom f.injective

/-- If every branch set of a minor model of `H` in `G` has at most one vertex, then `G` contains
`H`. -/
theorem MinorModel.isContained (M : G.MinorModel H) (hM : ∀ w, (M.branch w).Subsingleton) :
    H ⊑ G := by
  choose f hf using M.nonempty_branch
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b (hab : f a = f b) ↦
    M.eq_of_mem_branch (hf a) (hab ▸ hf b)⟩⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj a b hab
  rwa [hM a (hf a) hx, hM b (hf b) hy]

/-- Every graph is a minor of itself. -/
@[refl]
theorem IsMinor.refl (G : SimpleGraph V) : G.IsMinor G :=
  IsMinor.of_injective (Hom.id) Function.injective_id

/-- **Transitivity**: a minor of a minor of `G` is a minor of `G`. -/
theorem IsMinor.trans (h₁ : G.IsMinor H) (h₂ : H.IsMinor K) : G.IsMinor K :=
  let ⟨M₁⟩ := h₁
  let ⟨M₂⟩ := h₂
  (M₁.trans M₂).isMinor

/-- **Complete minors contain all others**: if the complete graph on `U` is a minor of `G`, then so
is every graph whose vertex type embeds into `U`. -/
theorem IsMinor.of_top (h : G.IsMinor (⊤ : SimpleGraph U)) (f : W ↪ U) : G.IsMinor H :=
  h.trans (.of_injective ⟨f, fun hab ↦ f.injective.ne hab.ne⟩ f.injective)

/-- **Coning off a complete minor**: if `K_t` is a minor of the subgraph induced on `s`, and `T` is
a connected set disjoint from `s` such that every vertex of `s` has a neighbour in `T`, then
`K_{t+1}` is a minor of `G`. -/
theorem IsMinor.top_fin_succ {s T : Set V} {t : ℕ}
    (h : (G.induce s).IsMinor (⊤ : SimpleGraph (Fin t))) (hT : (G.induce T).Connected)
    (hdis : Disjoint T s) (hadj : ∀ x ∈ s, ∃ u ∈ T, G.Adj u x) :
    G.IsMinor (⊤ : SimpleGraph (Fin (t + 1))) := by
  obtain ⟨M⟩ := h
  -- read the branch sets of `M` in `G`
  let f : G.induce s ↪g G := Embedding.induce s
  let M' := (MinorModel.ofInjective f.toHom f.injective).trans M
  have hM' (i) : M'.branch i ⊆ s := by
    simp only [M', f, MinorModel.trans_branch, MinorModel.ofInjective_branch,
      RelEmbedding.coe_toRelHom, Embedding.comap_apply, Function.Embedding.subtype_apply]
    exact Set.iUnion₂_subset fun w _ ↦ Set.singleton_subset_iff.2 w.property
  have hT' (i) : ∃ u ∈ T, ∃ x ∈ M'.branch i, G.Adj u x := by
    obtain ⟨x, hx⟩ := M'.nonempty_branch i
    obtain ⟨u, hu, hux⟩ := hadj x (hM' i hx)
    exact ⟨u, hu, x, hx, hux⟩
  refine ⟨MinorModel.mk (Fin.cons T M'.branch)
    (M'.pairwise_disjoint.disjoint_fin_cons fun i ↦ hdis.mono_right (hM' i)) ?_ ?_⟩
  · intro i
    cases i using Fin.cases
    · rw [Fin.cons_zero]
      exact hT
    · rw [Fin.cons_succ]
      exact M'.connected _
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · exact absurd rfl hij.ne
    · exact hT' _
    · obtain ⟨u, hu, x, hx, hux⟩ := hT' _
      exact ⟨x, hx, u, hu, hux.symm⟩
    · exact M'.exists_adj _ _ (ne_of_apply_ne Fin.succ hij.ne)

/-- Choosing one vertex per branch embeds the vertex type of a minor into that of the graph. -/
theorem IsMinor.nonempty_embedding (h : G.IsMinor H) : Nonempty (W ↪ V) := by
  obtain ⟨M⟩ := h
  choose f hf using M.nonempty_branch
  exact ⟨⟨f, fun w w' he ↦ M.eq_of_mem_branch (hf w) (he ▸ hf w')⟩⟩

/-- A minor of a finite graph has finitely many vertices. -/
theorem IsMinor.finite [Finite V] (h : G.IsMinor H) : Finite W :=
  let ⟨f⟩ := h.nonempty_embedding
  Finite.of_injective f f.injective

/-- A minor of a graph on a finite vertex type has at most as many vertices. -/
theorem IsMinor.card_le [Finite V] (h : G.IsMinor H) : Nat.card W ≤ Nat.card V :=
  let ⟨f⟩ := h.nonempty_embedding
  Nat.card_le_card_of_injective f f.injective

/-! ### `K₃` minors and cycles -/

/-- A graph with a cycle has `K₃` as a minor. -/
private theorem isMinor_top_fin_three_of_not_isAcyclic (h : ¬ G.IsAcyclic) :
    G.IsMinor (⊤ : SimpleGraph (Fin 3)) := by
  -- on a cycle `v a z ... w v`, take the branch sets `{v}`, `{a}` and `{z, ..., w}`
  obtain ⟨v, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ a _ hva p =>
    rw [Walk.cons_isCycle_iff] at hc
    obtain ⟨hp, hvp⟩ := hc
    cases p with
    | nil => exact absurd hva (G.loopless.irrefl v)
    | @cons _ z _ haz p' =>
      rw [Walk.cons_isPath_iff] at hp
      obtain ⟨hp', hap'⟩ := hp
      have hzv : z ≠ v := by
        rintro rfl
        exact hvp (by simp [Sym2.eq_swap])
      have hrev := hp'.reverse
      have haq : a ∉ p'.reverse.support := by simpa using hap'
      generalize p'.reverse = q at hrev haq
      cases q with
      | nil => exact absurd rfl hzv
      | @cons _ w _ hvw r =>
        rw [Walk.cons_isPath_iff] at hrev
        rw [Walk.support_cons, List.mem_cons, not_or] at haq
        refine ⟨MinorModel.mk ![{v}, {a}, {x | x ∈ r.support}] ?_ ?_ ?_⟩
        · have := hva.ne
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
        · intro i
          fin_cases i
          · simp
          · simp
          · exact r.connected_induce_support
        · intro i j hij
          -- The branch vector reduces to the two singletons and the support of r.
          fin_cases i <;> fin_cases j <;> first
            | exact (hij.ne rfl).elim
            | exact ⟨v, rfl, a, rfl, hva⟩
            | exact ⟨a, rfl, v, rfl, hva.symm⟩
            | exact ⟨v, rfl, w, r.start_mem_support, hvw⟩
            | exact ⟨w, r.start_mem_support, v, rfl, hvw.symm⟩
            | exact ⟨a, rfl, z, r.end_mem_support, haz⟩
            | exact ⟨z, r.end_mem_support, a, rfl, haz.symm⟩

/-- A graph with `K₃` as a minor has a cycle. -/
private theorem not_isAcyclic_of_isMinor_top_fin_three (h : G.IsMinor (⊤ : SimpleGraph (Fin 3))) :
    ¬ G.IsAcyclic := by
  -- the edge joining the first two branch sets is no bridge: its ends are joined through the
  -- third branch set
  obtain ⟨M⟩ := h
  obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := M.exists_adj 0 1 (by simp)
  obtain ⟨b₂, hb₂, c₂, hc₂, hbc⟩ := M.exists_adj 1 2 (by simp)
  obtain ⟨c₃, hc₃, a₃, ha₃, hca⟩ := M.exists_adj 2 0 (by simp)
  set G' := G.deleteEdges {s(a₁, b₁)}
  have hne : ∀ {i j : Fin 3} {x : V}, x ∈ M.branch i → i ≠ j → x ∉ M.branch j :=
    fun hx hij hx' ↦ hij (M.eq_of_mem_branch hx hx')
  -- inside a branch set that misses `a₁` or `b₁`, every edge of `G` is an edge of `G'`
  have hin : ∀ i, (a₁ ∉ M.branch i ∨ b₁ ∉ M.branch i) → ∀ x ∈ M.branch i, ∀ y ∈ M.branch i,
      G'.Reachable x y := by
    intro i hi x hx y hy
    refine ((M.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
      ⟨Subtype.val, fun {p q} hpq ↦ ?_⟩
    refine (deleteEdges_adj ..).2 ⟨induce_adj.1 hpq, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all
  -- an edge of `G` at a vertex of the third branch set is an edge of `G'`
  have hC : ∀ {x y}, x ∈ M.branch 2 → G.Adj x y → G'.Adj x y := by
    intro x y hx hxy
    refine (deleteEdges_adj ..).2 ⟨hxy, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    exacts [hne ha₁ (by simp) hx, hne hb₁ (by simp) hx]
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro hbr
  refine isBridge_iff.1 (hbr hab) ?_
  exact (hin 0 (.inr (hne hb₁ (by simp))) a₁ ha₁ a₃ ha₃).trans <|
    (hC hc₃ hca).symm.reachable.trans <| (hin 2 (.inl (hne ha₁ (by simp))) c₃ hc₃ c₂ hc₂).trans <|
    (hC hc₂ hbc.symm).reachable.trans (hin 1 (.inl (hne ha₁ (by simp))) b₂ hb₂ b₁ hb₁)

/-- **`K₃` minors**: `K₃` is a minor of `G` if and only if `G` has a cycle. -/
theorem isMinor_top_fin_three_iff_not_isAcyclic :
    G.IsMinor (⊤ : SimpleGraph (Fin 3)) ↔ ¬ G.IsAcyclic :=
  ⟨not_isAcyclic_of_isMinor_top_fin_three, isMinor_top_fin_three_of_not_isAcyclic⟩

/-! ### `K_{1,3}` minors and vertices with at least three neighbours -/

/-- **`K_{1,3}` minors**: `K_{1,3}` is a minor of `G` if and only if some vertex of `G` has at
least three neighbours. -/
theorem isMinor_completeBipartiteGraph_fin_one_fin_three_iff :
    G.IsMinor (completeBipartiteGraph (Fin 1) (Fin 3)) ↔ ∃ v, 3 ≤ (G.neighborSet v).encard := by
  constructor
  · rintro ⟨M⟩
    choose b hb l hl hbl using fun i : Fin 3 ↦ M.exists_adj (.inl 0) (.inr i) (by simp)
    have hlB : ∀ i, l i ∉ M.branch (.inl 0) := fun i h ↦
      Sum.inr_ne_inl (M.eq_of_mem_branch (hl i) h)
    have hll : ∀ {i j}, i ≠ j → l i ≠ l j := fun hij h ↦
      hij (Sum.inr_injective (M.eq_of_mem_branch (hl _) (h ▸ hl _)))
    obtain ⟨w, _, hw⟩ := (M.connected _).preconnected.exists_three_le_encard_neighborSet
      (hb 0) (hb 1) (hb 2) (hlB 0) (hlB 1) (hlB 2) (hbl 0) (hbl 1) (hbl 2)
      (hll (by decide)) (hll (by decide)) (hll (by decide))
    exact ⟨w, hw⟩
  · rintro ⟨v, hv⟩
    obtain ⟨f, hf, hfi⟩ := (Set.le_encard_iff_exists_fin_injective (G.neighborSet v) 3).1 hv
    have hadj : ∀ i, G.Adj v (f i) := fun i ↦ (G.mem_neighborSet v (f i)).mp (hf i)
    refine IsMinor.of_injective ⟨Sum.elim (fun _ ↦ v) f, ?_⟩ ?_
    · rintro (i | i) (j | j) h <;> simp at h
      · exact hadj j
      · exact (hadj i).symm
    · exact Function.Injective.sumElim (fun _ _ _ ↦ Subsingleton.elim _ _) hfi
        (fun _ j ↦ (hadj j).ne)

/-- **`K_{1,3}` minors**, locally finite form: `K_{1,3}` is a minor of a locally finite graph `G`
if and only if some vertex of `G` has degree at least `3`. -/
theorem isMinor_completeBipartiteGraph_fin_one_fin_three_iff_exists_three_le_degree
    [G.LocallyFinite] :
    G.IsMinor (completeBipartiteGraph (Fin 1) (Fin 3)) ↔ ∃ v, 3 ≤ G.degree v := by
  simp only [isMinor_completeBipartiteGraph_fin_one_fin_three_iff, encard_neighborSet,
    Nat.ofNat_le_cast]

end SimpleGraph
