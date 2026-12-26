/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Matrix.Basis
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Combinatorics.SimpleGraph.SpanningForest

/-!
# Flows on a simple graph with values in an abelian group

A flow on a finite simple graph `G` with values in an additive abelian group `Γ` is a function
`f : V → V → Γ` that vanishes on nonadjacent pairs, changes sign when its arguments are
exchanged, and sums to zero around every vertex. Fixing an orientation of `G` and keeping the
values on the chosen direction of each edge identifies these functions with the usual flows of
that orientation, so no orientation is needed to define them. They form a group
`G.flowGroup Γ`. Restricting to the darts of `G` identifies it with the kernel of the unit
divergence `SimpleGraph.unitDivergence` on `1`-cochains: this is
`SimpleGraph.flowGroupEquivKerUnitDivergence`, in
`TauCeti.Combinatorics.SimpleGraph.Flow.UnitDivergence`.

The total flow across any cut is zero, so a flow vanishes on every bridge. An edge that is not a
bridge closes a cycle, along which any prescribed value can be sent. Hence deleting a bridge does
not change the group of flows, while deleting any other edge divides its order by that of `Γ`.
Adding the remaining edges to a spanning forest one at a time shows that a graph with `n`
vertices, `m` edges and `c` connected components has `|Γ| ^ (m + c - n)` flows: their number
depends on `Γ` only through its order.

## Main definitions

* `SimpleGraph.flowGroup G Γ`: the group of `Γ`-valued flows on `G`.
* `SimpleGraph.flowGroupRelabel Γ e`: the isomorphism between the groups of flows on two graphs
  given by a graph isomorphism `e`.

## Main results

* `SimpleGraph.mem_flowGroup_deleteEdges_iff`,
  `SimpleGraph.mem_flowGroup_deleteEdges_singleton_iff`: the flows on `G` without some edges are
  the flows on `G` that vanish on them.
* `SimpleGraph.sum_sum_compl_eq_zero_of_mem_flowGroup`: the total flow out of a set of vertices
  is zero.
* `SimpleGraph.IsBridge.eq_zero_of_mem_flowGroup`: a flow vanishes on a bridge.
* `SimpleGraph.exists_mem_flowGroup_apply_eq`: a flow can take any value on an edge that is not
  a bridge.
* `SimpleGraph.natCard_flowGroup`: the number of flows is `|Γ| ^ (m + c - n)`.

## References

* W. T. Tutte, *A contribution to the theory of chromatic polynomials*, Canad. J. Math. 6
  (1954), 80–91.
* R. Diestel, *Graph Theory*, fifth edition, Springer, 2017, §6.1 and §6.3.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {Γ : Type*} [AddCommGroup Γ]
  {f : V → V → Γ} {u v : V}

variable (G Γ) in
/-- The group of **flows** on a finite simple graph `G` with values in an additive abelian group
`Γ`: the functions `f : V → V → Γ` that vanish on nonadjacent pairs, satisfy `f v u = -f u v`,
and have `∑ v, f u v = 0` for every vertex `u`. -/
def flowGroup : AddSubgroup (V → V → Γ) where
  carrier := {f | (∀ u v, ¬G.Adj u v → f u v = 0) ∧ (∀ u v, f v u = -f u v) ∧
    ∀ u, ∑ v, f u v = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf', hf''⟩ ⟨hg, hg', hg''⟩
    refine ⟨fun u v h ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_⟩
    · simp [hf u v h, hg u v h]
    · simp [hf' u v, hg' u v, add_comm]
    · simp [sum_add_distrib, hf'' u, hg'' u]
  neg_mem' := by
    rintro f ⟨hf, hf', hf''⟩
    exact ⟨fun u v h ↦ by simp [hf u v h], fun u v ↦ by simp [hf' u v], fun u ↦ by simp [hf'' u]⟩

/-- A function is a flow exactly when it vanishes on nonadjacent pairs, is skew-symmetric, and
sums to zero around every vertex. -/
theorem mem_flowGroup_iff : f ∈ G.flowGroup Γ ↔
    (∀ u v, ¬G.Adj u v → f u v = 0) ∧ (∀ u v, f v u = -f u v) ∧ ∀ u, ∑ v, f u v = 0 := .rfl

/-- A flow on a subgraph is a flow on the graph. -/
@[gcongr]
theorem flowGroup_mono (h : G ≤ H) : G.flowGroup Γ ≤ H.flowGroup Γ :=
  fun _ hf ↦ ⟨fun u v huv ↦ hf.1 u v fun h' ↦ huv (h h'), hf.2⟩

/-- The flows on `G.deleteEdges s` are the flows on `G` that vanish on the pairs in `s`. -/
theorem mem_flowGroup_deleteEdges_iff {s : Set (Sym2 V)} :
    f ∈ (G.deleteEdges s).flowGroup Γ ↔ f ∈ G.flowGroup Γ ∧ ∀ u v, s(u, v) ∈ s → f u v = 0 := by
  refine ⟨fun hf ↦ ⟨flowGroup_mono (G.deleteEdges_le s) hf, fun u v huv ↦ hf.1 u v ?_⟩,
    fun ⟨hf, hs⟩ ↦ ⟨fun u v huv ↦ ?_, hf.2⟩⟩
  · simp [huv]
  · by_cases h : s(u, v) ∈ s
    · exact hs u v h
    · exact hf.1 u v fun h' ↦ huv (deleteEdges_adj.2 ⟨h', h⟩)

/-- The flows on `G` without the edge `uv` are the flows on `G` that vanish at `(u, v)`. -/
theorem mem_flowGroup_deleteEdges_singleton_iff :
    f ∈ (G.deleteEdges {s(u, v)}).flowGroup Γ ↔ f ∈ G.flowGroup Γ ∧ f u v = 0 := by
  rw [mem_flowGroup_deleteEdges_iff, and_congr_right_iff]
  refine fun hf ↦ ⟨fun h ↦ h u v rfl, fun h x y hxy ↦ ?_⟩
  rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rw [hf.2.1, h, neg_zero]

section Relabel

variable {W : Type*} [Fintype W] {K : SimpleGraph W}

/-- A function on pairs of vertices is a flow exactly when it is one after relabelling the
vertices along a graph isomorphism. -/
theorem Iso.comp_mem_flowGroup_iff (e : G ≃g K) {f : W → W → Γ} :
    (fun u v ↦ f (e u) (e v)) ∈ G.flowGroup Γ ↔ f ∈ K.flowGroup Γ := by
  have hsum (u : V) : ∑ v, f (e u) (e v) = ∑ y, f (e u) y := Equiv.sum_comp e.toEquiv (f (e u))
  rw [mem_flowGroup_iff, mem_flowGroup_iff]
  simp only [e.surjective.forall, hsum, e.map_adj_iff]

variable (Γ) in
/-- A graph isomorphism identifies the groups of flows on its two graphs, by relabelling the
vertices. -/
def flowGroupRelabel (e : G ≃g K) : G.flowGroup Γ ≃+ K.flowGroup Γ where
  toFun f := ⟨fun x y ↦ f.val (e.symm x) (e.symm y), e.symm.comp_mem_flowGroup_iff.2 f.property⟩
  invFun f := ⟨fun u v ↦ f.val (e u) (e v), e.comp_mem_flowGroup_iff.2 f.property⟩
  left_inv f := by ext u v; simp
  right_inv f := by ext x y; simp
  map_add' _ _ := rfl

/-- The relabelled flow takes at a pair the value of the flow at the inverse image of the pair. -/
@[simp]
theorem flowGroupRelabel_apply (e : G ≃g K) (f : G.flowGroup Γ) (x y : W) :
    (flowGroupRelabel Γ e f).val x y = f.val (e.symm x) (e.symm y) :=
  (rfl)

/-- The inverse of relabelling along `e` is relabelling along `e.symm`. -/
@[simp]
theorem flowGroupRelabel_symm (e : G ≃g K) :
    (flowGroupRelabel Γ e).symm = flowGroupRelabel Γ e.symm := by
  ext f u v
  rfl

/-- Relabelling along the identity fixes every flow. -/
@[simp]
theorem flowGroupRelabel_refl :
    flowGroupRelabel Γ (Iso.refl : G ≃g G) = AddEquiv.refl (G.flowGroup Γ) := by
  ext f u v
  rfl

/-- Successive relabellings compose. -/
theorem flowGroupRelabel_comp {X : Type*} [Fintype X] {L : SimpleGraph X} (e : G ≃g K)
    (e' : K ≃g L) :
    flowGroupRelabel Γ (e'.comp e) = (flowGroupRelabel Γ e).trans (flowGroupRelabel Γ e') := by
  ext f x y
  rfl

end Relabel

/-- **Conservation across a cut**: the total flow out of a set of vertices is zero. -/
theorem sum_sum_compl_eq_zero_of_mem_flowGroup [DecidableEq V] (hf : f ∈ G.flowGroup Γ)
    (S : Finset V) : ∑ x ∈ S, ∑ y ∈ Sᶜ, f x y = 0 := by
  obtain ⟨hadj, hskew, hsum⟩ := hf
  -- The flow inside `S` cancels in pairs.
  have hS : ∑ x ∈ S, ∑ y ∈ S, f x y = 0 :=
    S.sum_sum_eq_zero_of_diag (fun x _ ↦ hadj x x G.irrefl)
      fun x _ y _ _ ↦ by rw [hskew x y, add_neg_cancel]
  have h : ∑ x ∈ S, ∑ y, f x y = 0 := sum_eq_zero fun x _ ↦ hsum x
  simpa [← sum_add_sum_compl S, sum_add_distrib, hS] using h

/-- A flow vanishes on every bridge. -/
theorem IsBridge.eq_zero_of_mem_flowGroup (h : G.IsBridge s(u, v)) (hf : f ∈ G.flowGroup Γ) :
    f u v = 0 := by
  classical
  -- The side of `u` is a cut that only `uv` crosses.
  have hu := self_mem_edgeSide G u v
  have hv : v ∈ (G.edgeSide u v)ᶜ := mem_compl.2 h.notMem_edgeSide
  have hcross : ∀ x ∈ G.edgeSide u v, ∀ y ∈ (G.edgeSide u v)ᶜ, ¬(x = u ∧ y = v) → f x y = 0 := by
    intro x hx y hy hxy
    refine hf.1 x y fun hadj ↦ ?_
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.1 he with h' | ⟨rfl, rfl⟩
      · exact hxy h'
      · exact mem_compl.1 hy hu
    · exact mem_compl.1 hy ((hadj.mem_edgeSide_iff he).1 hx)
  have hcut := sum_sum_compl_eq_zero_of_mem_flowGroup hf (G.edgeSide u v)
  rwa [sum_eq_single_of_mem u hu fun x hx hxu ↦ sum_eq_zero fun y hy ↦
      hcross x hx y hy fun h ↦ hxu h.1,
    sum_eq_single_of_mem v hv fun y hy hyv ↦ hcross u hu y hy fun h ↦ hyv h.2] at hcut

/-- Deleting a bridge does not change the group of flows. -/
theorem IsBridge.flowGroup_deleteEdges {e : Sym2 V} (h : G.IsBridge e) :
    (G.deleteEdges {e}).flowGroup Γ = G.flowGroup Γ := by
  induction e using Sym2.ind with
  | _ u v =>
    ext f
    rw [mem_flowGroup_deleteEdges_singleton_iff, and_iff_left_iff_imp]
    exact h.eq_zero_of_mem_flowGroup

/-- A forest has no nonzero flow. -/
theorem IsAcyclic.flowGroup_eq_bot (h : G.IsAcyclic) : G.flowGroup Γ = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun f hf ↦ ?_
  ext u v
  by_cases huv : G.Adj u v
  · exact (isAcyclic_iff_forall_adj_isBridge.1 h huv).eq_zero_of_mem_flowGroup hf
  · exact hf.1 u v huv

/-- The graph without edges has no nonzero flow. -/
@[simp]
theorem flowGroup_bot : (⊥ : SimpleGraph V).flowGroup Γ = ⊥ :=
  isAcyclic_bot.flowGroup_eq_bot

/-- A value `c` can be sent along an edge `uv` of `G`, from `u` to `v`. -/
private lemma exists_sum_eq_of_adj [DecidableEq V] (huv : G.Adj u v) (c : Γ) :
    ∃ g : V → V → Γ, (∀ x y, ¬G.Adj x y → g x y = 0) ∧ (∀ x y, g y x = -g x y) ∧
      (∀ x, ∑ y, g x y = (if u = x then c else 0) - if v = x then c else 0) ∧ g u v = c := by
  refine ⟨fun x y ↦ Matrix.single u v c x y - Matrix.single v u c x y, fun x y hxy ↦ ?_,
    fun x y ↦ ?_, fun x ↦ ?_, ?_⟩
  · have h₁ : ¬(u = x ∧ v = y) := by rintro ⟨rfl, rfl⟩; exact hxy huv
    have h₂ : ¬(v = x ∧ u = y) := by rintro ⟨rfl, rfl⟩; exact hxy huv.symm
    simp only [Matrix.single_apply_of_ne _ _ _ _ _ h₁, Matrix.single_apply_of_ne _ _ _ _ _ h₂,
      sub_zero]
  · simp only [Matrix.single_apply, and_comm, neg_sub]
  · simp [Matrix.single_apply, ite_and]
  · simp [huv.ne]

/-- If `u` and `v` are connected in `G`, a value `c` can be sent from `u` to `v` in `G`. -/
private lemma exists_sum_eq_of_reachable [DecidableEq V] (h : G.Reachable u v) (c : Γ) :
    ∃ g : V → V → Γ, (∀ x y, ¬G.Adj x y → g x y = 0) ∧ (∀ x y, g y x = -g x y) ∧
      ∀ x, ∑ y, g x y = (if u = x then c else 0) - if v = x then c else 0 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | cons hab _ ih =>
    obtain ⟨g, hg, hg', hg''⟩ := ih
    obtain ⟨k, hk, hk', hk'', -⟩ := exists_sum_eq_of_adj hab c
    refine ⟨fun x y ↦ k x y + g x y, fun x y hxy ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [hk x y hxy, hg x y hxy, add_zero]
    · simp only [hk' x y, hg' x y, neg_add]
    · simp only [sum_add_distrib, hk'', hg'', sub_add_sub_cancel]

/-- A flow can take any value on an edge that is not a bridge. -/
theorem exists_mem_flowGroup_apply_eq (huv : G.Adj u v) (h : ¬G.IsBridge s(u, v)) (c : Γ) :
    ∃ f ∈ G.flowGroup Γ, f u v = c := by
  classical
  -- Send `c` along the edge, and back through the rest of the graph.
  obtain ⟨k, hk, hk', hk'', hkc⟩ := exists_sum_eq_of_adj huv c
  obtain ⟨g, hg, hg', hg''⟩ := exists_sum_eq_of_reachable (not_not.1 (isBridge_iff.not.1 h)) c
  refine ⟨fun x y ↦ k x y - g x y, ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · simp only [hk x y hxy, hg x y fun h' ↦ hxy (deleteEdges_le _ h'), sub_zero]
  · simp only [hk' x y, hg' x y, neg_sub_neg, neg_sub]
  · simp only [sum_sub_distrib, hk'', hg'', sub_self]
  · simp only [hkc, hg u v (by simp), sub_zero]

/-- Deleting an edge that is not a bridge divides the number of flows by the order of `Γ`. -/
theorem natCard_flowGroup_deleteEdges_mul {e : Sym2 V} (he : e ∈ G.edgeSet)
    (h : ¬G.IsBridge e) :
    Nat.card ((G.deleteEdges {e}).flowGroup Γ) * Nat.card Γ = Nat.card (G.flowGroup Γ) := by
  induction e using Sym2.ind with
  | _ u v =>
    let φ : G.flowGroup Γ →+ Γ :=
      ((Pi.evalAddMonoidHom _ v).comp (Pi.evalAddMonoidHom _ u)).comp (G.flowGroup Γ).subtype
    have hφ_apply (f : G.flowGroup Γ) : φ f = f.val u v := rfl
    have hφ : Function.Surjective φ := fun c ↦ by
      obtain ⟨f, hf, hfc⟩ := exists_mem_flowGroup_apply_eq he h c
      exact ⟨⟨f, hf⟩, (hφ_apply _).trans hfc⟩
    -- The flows that vanish on the edge are the flows of the graph without it.
    have hker : φ.ker = ((G.deleteEdges {s(u, v)}).flowGroup Γ).addSubgroupOf (G.flowGroup Γ) := by
      ext f
      rw [AddMonoidHom.mem_ker, hφ_apply, AddSubgroup.mem_addSubgroupOf,
        mem_flowGroup_deleteEdges_singleton_iff, and_iff_right f.property]
    rw [← AddSubgroup.card_ker_mul_card_of_surjective hφ, hker, Nat.card_congr
      (AddSubgroup.addSubgroupOfEquivOfLe (flowGroup_mono (deleteEdges_le _))).toEquiv]

/-- The number of flows on a graph, counted from a spanning forest: each further edge
multiplies it by the order of `Γ`. -/
private lemma natCard_flowGroup_of_isSpanningForest {F : SimpleGraph V} {n : ℕ}
    (hF : F.IsSpanningForest G) (hn : (G.edgeSet \ F.edgeSet).ncard = n) :
    Nat.card (G.flowGroup Γ) = Nat.card Γ ^ n := by
  induction n generalizing G with
  | zero =>
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty, edgeSet_subset_edgeSet] at hn
    rw [IsAcyclic.flowGroup_eq_bot (hF.isAcyclic.anti hn), pow_zero, AddSubgroup.card_bot]
  | succ n ih =>
    obtain ⟨e, he, heF⟩ : (G.edgeSet \ F.edgeSet).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hle : F ≤ G.deleteEdges {e} := by
      rw [← edgeSet_subset_edgeSet, edgeSet_deleteEdges]
      exact Set.subset_sdiff_singleton (edgeSet_mono hF.le) heF
    have hF' := hF.of_le_of_le hle (deleteEdges_le _)
    have hbridge : ¬G.IsBridge e := by
      induction e using Sym2.ind with
      | _ u v =>
        exact isBridge_iff.not.2 (not_not.2
          (hF'.reachable_iff.1 (hF.reachable_iff.2 (Adj.reachable he))))
    rw [← natCard_flowGroup_deleteEdges_mul he hbridge, ih hF' ?_, pow_succ]
    rw [edgeSet_deleteEdges, Set.sdiff_sdiff_comm,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_sdiff_of_mem he heF), hn, Nat.add_sub_cancel]

/-- **The number of flows**: a finite graph with `n` vertices, `m` edges and `c` connected
components has `|Γ| ^ (m + c - n)` flows with values in `Γ`. The exponent is never truncated, as
a graph has at least `n - c` edges. If `Γ` is infinite, `Nat.card Γ = 0` and the formula says
that there are infinitely many flows unless `G` is a forest. -/
theorem natCard_flowGroup (G : SimpleGraph V) (Γ : Type*) [AddCommGroup Γ] :
    Nat.card (G.flowGroup Γ) =
      Nat.card Γ ^ (G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V) := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  refine natCard_flowGroup_of_isSpanningForest hF ?_
  have h₁ := hF.ncard_edgeSet_add_card_connectedComponent
  have h₂ := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hF.le) (Set.toFinite _)
  omega

end SimpleGraph
