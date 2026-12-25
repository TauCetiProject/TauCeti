/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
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

## Main results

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
  ext f
  rw [mem_flowGroup_deleteEdges_iff, and_iff_left_iff_imp]
  rintro hf u v rfl
  exact h.eq_zero_of_mem_flowGroup hf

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

/-- The value `c` sent along the pair `(u, v)`: `c` at `(u, v)`, `-c` at `(v, u)`, and `0`
elsewhere. -/
private def single [DecidableEq V] (u v : V) (c : Γ) (x y : V) : Γ :=
  (if x = u ∧ y = v then c else 0) - if x = v ∧ y = u then c else 0

private lemma sum_single [DecidableEq V] (u v : V) (c : Γ) (x : V) :
    ∑ y, single u v c x y = (if x = u then c else 0) - if x = v then c else 0 := by
  simp [single, ite_and]

omit [Fintype V] in
private lemma single_eq_zero_of_not_adj [DecidableEq V] (huv : G.Adj u v) (c : Γ) {x y : V}
    (hxy : ¬G.Adj x y) : single u v c x y = 0 := by
  have h₁ : ¬(x = u ∧ y = v) := by rintro ⟨rfl, rfl⟩; exact hxy huv
  have h₂ : ¬(x = v ∧ y = u) := by rintro ⟨rfl, rfl⟩; exact hxy huv.symm
  simp [single, h₁, h₂]

omit [Fintype V] in
private lemma single_swap [DecidableEq V] (u v : V) (c : Γ) (x y : V) :
    single u v c y x = -single u v c x y := by
  simp only [single, and_comm, neg_sub]

/-- If `u` and `v` are connected in `G`, a value `c` can be sent from `u` to `v` in `G`. -/
private lemma exists_sum_eq_of_reachable [DecidableEq V] (h : G.Reachable u v) (c : Γ) :
    ∃ g : V → V → Γ, (∀ x y, ¬G.Adj x y → g x y = 0) ∧ (∀ x y, g y x = -g x y) ∧
      ∀ x, ∑ y, g x y = (if x = u then c else 0) - if x = v then c else 0 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | @cons a b d hab _ ih =>
    obtain ⟨g, hg, hg', hg''⟩ := ih
    refine ⟨fun x y ↦ single a b c x y + g x y, fun x y hxy ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [single_eq_zero_of_not_adj hab c hxy, hg x y hxy, add_zero]
    · simp only [single_swap a b c x y, hg' x y, neg_add]
    · simp only [sum_add_distrib, sum_single, hg'']
      abel

/-- A flow can take any value on an edge that is not a bridge. -/
theorem exists_mem_flowGroup_apply_eq (huv : G.Adj u v) (h : ¬G.IsBridge s(u, v)) (c : Γ) :
    ∃ f ∈ G.flowGroup Γ, f u v = c := by
  classical
  -- Send `c` along the edge, and back through the rest of the graph.
  obtain ⟨g, hg, hg', hg''⟩ := exists_sum_eq_of_reachable (not_not.1 (isBridge_iff.not.1 h)) c
  refine ⟨fun x y ↦ single u v c x y - g x y, ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · simp only [single_eq_zero_of_not_adj huv c hxy, hg x y fun h' ↦ hxy (deleteEdges_le _ h'),
      sub_zero]
  · simp only [single_swap u v c x y, hg' x y, neg_sub_neg, neg_sub]
  · simp only [sum_sub_distrib, sum_single, hg'', sub_self]
  · have hne : ¬(u = v ∧ v = u) := fun h' ↦ huv.ne h'.1
    simp [single, hne, hg u v (by simp)]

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
    rw [← AddSubgroup.card_ker_mul_card_of_surjective hφ]
    refine congrArg (· * _) (Nat.card_congr
      { toFun := fun f ↦ ⟨⟨f, flowGroup_mono (deleteEdges_le _) f.property⟩, ?_⟩
        invFun := fun f ↦ ⟨f.val,
          mem_flowGroup_deleteEdges_iff.2 ⟨f.val.property, fun x y hxy ↦ ?_⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    · rw [AddMonoidHom.mem_ker, hφ_apply]
      exact (mem_flowGroup_deleteEdges_iff.1 f.property).2 u v rfl
    · have hf : f.val.val u v = 0 := (hφ_apply _).symm.trans (AddMonoidHom.mem_ker.1 f.property)
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf
      · rw [f.val.property.2.1, hf, neg_zero]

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
    have hreach {x y : V} (h : G.Reachable x y) : (G.deleteEdges {e}).Reachable x y :=
      (hF.reachable_iff.2 h).mono hle
    have hbridge : ¬G.IsBridge e := by
      induction e using Sym2.ind with
      | _ u v => exact isBridge_iff.not.2 (not_not.2 (hreach (Adj.reachable he)))
    have hF' : F.IsSpanningForest (G.deleteEdges {e}) :=
      ⟨hle, hF.isAcyclic, funext₂ fun _ _ ↦ propext
        ⟨.mono hle, fun h ↦ hF.reachable_iff.2 (h.mono (deleteEdges_le _))⟩⟩
    rw [← natCard_flowGroup_deleteEdges_mul he hbridge, ih hF' ?_, pow_succ]
    rw [edgeSet_deleteEdges, Set.sdiff_sdiff_comm]
    have := Set.ncard_sdiff_singleton_add_one (Set.mem_sdiff_of_mem he heF) (Set.toFinite _)
    omega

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
