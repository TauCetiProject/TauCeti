/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Graph minors

A *minor model* of a simple graph `H` in a simple graph `G` assigns to every vertex `w` of `H` a
*branch set* `B_w` of vertices of `G`, such that the branch sets are pairwise disjoint, each
induces a connected (in particular nonempty) subgraph of `G`, and adjacent vertices of `H` have
branch sets joined by an edge of `G`. The graph `H` is a *minor* of `G`, written `G.IsMinor H`,
when such a model exists. On finite graphs this is the usual notion of a graph obtained from `G`
by deleting edges, deleting isolated vertices and contracting edges (A. E. Brouwer and
W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Section 7.2).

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
* `SimpleGraph.IsMinor.refl`, `SimpleGraph.IsMinor.trans`: being a minor is reflexive and
  transitive.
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

/-- Every graph is a minor of itself. -/
@[refl]
theorem IsMinor.refl (G : SimpleGraph V) : G.IsMinor G :=
  IsMinor.of_injective (Hom.id) Function.injective_id

/-- **Transitivity**: a minor of a minor of `G` is a minor of `G`. -/
theorem IsMinor.trans (h₁ : G.IsMinor H) (h₂ : H.IsMinor K) : G.IsMinor K :=
  let ⟨M₁⟩ := h₁
  let ⟨M₂⟩ := h₂
  (M₁.trans M₂).isMinor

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
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, top_adj, ne_eq,
              zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true, SimpleGraph.irrefl,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, exists_eq_left] at hij ⊢
          exacts [hva, ⟨w, r.start_mem_support, hvw⟩, hva.symm, ⟨z, r.end_mem_support, haz⟩,
            ⟨w, r.start_mem_support, hvw.symm⟩, ⟨z, r.end_mem_support, haz.symm⟩]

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

/-- Let `p` be a path from `u` to `v`, with a neighbour `a` of `u` and a neighbour `b ≠ a` of `v`
off the path. A vertex `s` of the path with a further neighbour `n` off the path, other than `a`
and `b`, has three distinct neighbours. -/
private theorem Walk.IsPath.exists_three_adj {u v a b s n : V} {p : G.Walk u v} (hp : p.IsPath)
    (hua : G.Adj u a) (hvb : G.Adj v b) (hab : a ≠ b) (ha : a ∉ p.support) (hb : b ∉ p.support)
    (hs : s ∈ p.support) (hsn : G.Adj s n) (hn : n ∉ p.support) (hna : n ≠ a) (hnb : n ≠ b) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj s x ∧ G.Adj s y ∧ G.Adj s z := by
  induction p generalizing a with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hs
    subst hs
    exact ⟨a, b, n, hab, hna.symm, hnb.symm, hua, hvb, hsn⟩
  | @cons u u' v huu' p ih =>
    rw [Walk.cons_isPath_iff] at hp
    simp only [Walk.support_cons, List.mem_cons, not_or] at ha hb hs hn
    rcases hs with rfl | hs
    · exact ⟨a, u', n, fun h ↦ ha.2 (h ▸ p.start_mem_support),
        hna.symm, fun h ↦ hn.2 (h ▸ p.start_mem_support), hua, huu', hsn⟩
    · exact ih hp.1 huu'.symm hvb (fun h ↦ hb.1 h.symm) hp.2 hb.2 hs hn.2 hn.1

/-- With `p` as in `Walk.IsPath.exists_three_adj`, a walk avoiding `a` and `b` from a vertex `s`
to the path, where `s` has a neighbour `n` off the path other than `a` and `b`, leads to a vertex
with three distinct neighbours. -/
private theorem Walk.IsPath.exists_three_adj_of_walk {u v a b s t n : V} {p : G.Walk u v}
    (hp : p.IsPath) (hua : G.Adj u a) (hvb : G.Adj v b) (hab : a ≠ b) (ha : a ∉ p.support)
    (hb : b ∉ p.support) (q : G.Walk s t) (ht : t ∈ p.support) (hqa : a ∉ q.support)
    (hqb : b ∉ q.support) (hsn : G.Adj s n) (hn : n ∉ p.support) (hna : n ≠ a) (hnb : n ≠ b) :
    ∃ w x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj w x ∧ G.Adj w y ∧ G.Adj w z := by
  induction q generalizing n with
  | nil => exact ⟨_, hp.exists_three_adj hua hvb hab ha hb ht hsn hn hna hnb⟩
  | @cons s s' t hss' q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hqa hqb
    by_cases hs : s ∈ p.support
    · exact ⟨s, hp.exists_three_adj hua hvb hab ha hb hs hsn hn hna hnb⟩
    · exact ih ht hqa.2 hqb.2 hss'.symm hs (Ne.symm hqa.1) (Ne.symm hqb.1)

/-- If a connected vertex set `B` has three distinct outside neighbours `l₁`, `l₂`, `l₃`, adjacent
to `b₁`, `b₂`, `b₃ ∈ B`, then some vertex of `G` has three distinct neighbours. -/
private theorem exists_three_adj_of_connected {B : Set V} (hB : (G.induce B).Connected)
    {b₁ b₂ b₃ l₁ l₂ l₃ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (hl₁ : l₁ ∉ B)
    (hl₂ : l₂ ∉ B) (hl₃ : l₃ ∉ B) (h₁ : G.Adj b₁ l₁) (h₂ : G.Adj b₂ l₂) (h₃ : G.Adj b₃ l₃)
    (h₁₂ : l₁ ≠ l₂) (h₁₃ : l₁ ≠ l₃) (h₂₃ : l₂ ≠ l₃) :
    ∃ w x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj w x ∧ G.Adj w y ∧ G.Adj w z := by
  classical
  let f : G.induce B →g G := (Embedding.induce B).toHom
  -- walks of `G.induce B`, mapped to `G`, stay in `B`
  have hsupp : ∀ {x y : B} (r : (G.induce B).Walk x y), ∀ z ∈ (r.map f).support, z ∈ B :=
    fun r ↦ r.forall_mem_support_map_induce
  let p := (hB.preconnected ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).some.toPath
  let q := (hB.preconnected ⟨b₃, hb₃⟩ ⟨b₁, hb₁⟩).some
  have hp : (p.val.map f).IsPath := Walk.IsPath.map Subtype.val_injective p.isPath
  -- the mapped walks run between `f ⟨bᵢ, _⟩`, which is `bᵢ` by the definition of `f`
  exact hp.exists_three_adj_of_walk h₁ h₂ h₁₂ (fun h ↦ hl₁ (hsupp _ _ h))
    (fun h ↦ hl₂ (hsupp _ _ h)) (q.map f) (Walk.start_mem_support _)
    (fun h ↦ hl₁ (hsupp _ _ h)) (fun h ↦ hl₂ (hsupp _ _ h)) h₃ (fun h ↦ hl₃ (hsupp _ _ h))
    h₁₃.symm h₂₃.symm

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
    obtain ⟨w, x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := exists_three_adj_of_connected
      (M.connected _) (hb 0) (hb 1) (hb 2) (hlB 0) (hlB 1) (hlB 2) (hbl 0) (hbl 1) (hbl 2)
      (hll (by decide)) (hll (by decide)) (hll (by decide))
    refine ⟨w, ?_⟩
    rw [← Set.encard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
    exact Set.encard_le_encard (by simp [Set.insert_subset_iff, hx, hy, hz])
  · rintro ⟨v, hv⟩
    obtain ⟨f, hf, hfi⟩ := (Set.le_encard_iff_exists_fin_injective (G.neighborSet v) 3).1 hv
    have hadj : ∀ i, G.Adj v (f i) := hf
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
