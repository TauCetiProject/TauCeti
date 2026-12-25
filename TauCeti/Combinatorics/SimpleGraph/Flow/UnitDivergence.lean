/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Cohomology.UnitDivergence
public import TauCeti.Combinatorics.SimpleGraph.Flow.Basic

/-!
# Flows as the kernel of the unit divergence

A flow on a finite simple graph `G` with values in an additive abelian group `Γ` is a function on
pairs of vertices that vanishes off the edges, whereas a `1`-cochain is a function on the darts of
`G` only. Restricting a flow to the darts, and extending a cochain by zero, identifies the group
of flows `G.flowGroup Γ` with the group of `1`-cochains of zero divergence, the kernel of
`SimpleGraph.unitDivergence`.

## Main definitions

* `SimpleGraph.flowGroupEquivKerUnitDivergence`: the additive equivalence between the flows on `G`
  and the kernel of the unit divergence.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {Γ : Type*}
  [AddCommGroup Γ]

/-- For a function that vanishes on nonadjacent pairs, the sum over the neighbours of a vertex is
the sum over all vertices. -/
private lemma sum_neighborSet_eq_sum {f : V → V → Γ} (hf : ∀ u v, ¬G.Adj u v → f u v = 0) (u : V) :
    ∑ w : G.neighborSet u, f u w = ∑ w, f u w :=
  (Finset.sum_subtype (G.neighborFinset u) (p := (· ∈ G.neighborSet u))
    (fun w ↦ G.mem_neighborFinset u w) (f u)).symm.trans <|
      Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦
        hf u w fun h ↦ hw ((G.mem_neighborFinset u w).2 h)

open Classical in
/-- The function on pairs of vertices that agrees with `σ` on the darts of `G` and is zero on the
nonadjacent pairs. -/
private noncomputable def extendDart (σ : G.Dart → Multiplicative Γ) (u v : V) : Γ :=
  if h : G.Adj u v then (σ ⟨(u, v), h⟩).toAdd else 0

omit [Fintype V] [G.LocallyFinite] in
private lemma extendDart_of_adj (σ : G.Dart → Multiplicative Γ) {u v : V} (h : G.Adj u v) :
    extendDart σ u v = (σ ⟨(u, v), h⟩).toAdd :=
  dite_eq_left h

omit [Fintype V] [G.LocallyFinite] in
private lemma extendDart_of_not_adj (σ : G.Dart → Multiplicative Γ) {u v : V}
    (h : ¬G.Adj u v) : extendDart σ u v = 0 :=
  dite_eq_right h

/-- A cochain of zero divergence extends by zero to a flow. -/
private lemma extendDart_mem_flowGroup {σ : G.oneCochains (Multiplicative Γ)}
    (hσ : G.unitDivergence σ = 1) : extendDart (σ : G.Dart → Multiplicative Γ) ∈ G.flowGroup Γ := by
  refine mem_flowGroup_iff.2 ⟨fun u v ↦ extendDart_of_not_adj _, fun u v ↦ ?_, fun u ↦ ?_⟩
  · by_cases h : G.Adj u v
    · rw [extendDart_of_adj _ h, extendDart_of_adj _ h.symm, ← toAdd_inv]
      exact congrArg _ (oneCochains_apply_symm σ ⟨(u, v), h⟩)
    · rw [extendDart_of_not_adj _ h, extendDart_of_not_adj _ fun h' ↦ h h'.symm, neg_zero]
  · rw [← sum_neighborSet_eq_sum (fun u v ↦ extendDart_of_not_adj _) u]
    have hu := congrFun (congrArg Multiplicative.toAdd hσ) u
    rw [unitDivergence_eq_sum] at hu
    refine (Finset.sum_congr rfl fun (w : G.neighborSet u) _ ↦ ?_).trans hu
    exact extendDart_of_adj _ w.property

variable (G Γ) in
/-- **Flows are the cochains of zero divergence**: restriction to the darts of `G` identifies the
group of `Γ`-valued flows on `G` with the kernel of the unit divergence. The inverse extends a
cochain by zero to the nonadjacent pairs. -/
noncomputable def flowGroupEquivKerUnitDivergence :
    G.flowGroup Γ ≃+ Additive (G.unitDivergence (A := Γ)).ker where
  toFun f := .ofMul ⟨⟨fun d ↦ .ofAdd (f.val d.fst d.snd), mem_oneCochains_iff.2 fun d ↦
      congrArg Multiplicative.ofAdd ((mem_flowGroup_iff.1 f.property).2.1 d.fst d.snd)⟩, by
    obtain ⟨hadj, -, hsum⟩ := mem_flowGroup_iff.1 f.property
    refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective (funext fun u ↦ ?_))
    rw [unitDivergence_eq_sum]
    exact (sum_neighborSet_eq_sum hadj u).trans (hsum u)⟩
  invFun c := ⟨extendDart (c.toMul.val : G.Dart → Multiplicative Γ),
    extendDart_mem_flowGroup (MonoidHom.mem_ker.1 c.toMul.property)⟩
  left_inv f := by
    ext u v
    by_cases h : G.Adj u v
    · exact extendDart_of_adj _ h
    · exact (extendDart_of_not_adj _ h).trans ((mem_flowGroup_iff.1 f.property).1 u v h).symm
  right_inv c := Additive.toMul.injective <| Subtype.ext <| Subtype.ext <| funext fun d ↦
    congrArg Multiplicative.ofAdd (extendDart_of_adj _ d.adj)
  map_add' _ _ := rfl

/-- The cochain of a flow takes the value `f u v` on the dart from `u` to `v`. -/
@[simp]
theorem flowGroupEquivKerUnitDivergence_apply (f : G.flowGroup Γ) (d : G.Dart) :
    (((G.flowGroupEquivKerUnitDivergence Γ f).toMul.val : G.Dart → Multiplicative Γ) d).toAdd =
      f.val d.fst d.snd :=
  (rfl)

/-- The flow of a cochain of zero divergence takes the value of the cochain on each dart. -/
theorem flowGroupEquivKerUnitDivergence_symm_apply_of_adj
    (c : Additive (G.unitDivergence (A := Γ)).ker) {u v : V} (h : G.Adj u v) :
    ((G.flowGroupEquivKerUnitDivergence Γ).symm c).val u v =
      ((c.toMul.val : G.Dart → Multiplicative Γ) ⟨(u, v), h⟩).toAdd :=
  extendDart_of_adj _ h

end SimpleGraph
