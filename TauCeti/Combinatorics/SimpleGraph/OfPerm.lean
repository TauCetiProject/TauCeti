/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# The graph of a permutation

A permutation `σ` of a type `α` has an underlying simple graph `σ.toSimpleGraph` on `α`, in which
`x` and `y` are adjacent when they are distinct and one is the image of the other. Its nontrivial
components are the nontrivial cycles of `σ`: a cycle of length `2` is a single edge, and a cycle of
length `n ≥ 3` is a cycle graph on `n` vertices.

The graph forgets the direction in which each cycle is traversed, and nothing else. So a graph whose
components are isolated vertices, single edges and cycles is the graph of exactly `2 ^ z`
permutations, where `z` is the number of components that are cycles on at least three vertices. This
is the source of the powers of two in the formulas of Harary and Sachs for the determinant and the
characteristic polynomial of the adjacency matrix of a graph.

## Main definitions

* `Equiv.Perm.toSimpleGraph`: the graph of a permutation.

## Main results

* `Equiv.Perm.reachable_toSimpleGraph_iff`: two points are joined by a walk exactly when they lie in
  the same cycle.
* `Equiv.Perm.natCard_connectedComponent_toSimpleGraph`: there are as many components as orbits.
* `Equiv.Perm.eq_or_eq_inv_of_toSimpleGraph_eq`: permutations with the same connected graph are
  equal or inverse to each other.
* `Equiv.Perm.toSimpleGraph_finRotate`: the graph of the rotation of `Fin n` is the cycle graph.
* `SimpleGraph.natCard_perm_toSimpleGraph_eq`: a graph whose components are all isomorphic to cycle
  graphs is the graph of `2 ^ z` permutations.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace Equiv.Perm

variable {α β : Type*} {σ τ : Perm α} {x y : α}

/-- The graph of a permutation `σ`: distinct points are adjacent when one is the image of the
other. -/
def toSimpleGraph (σ : Perm α) : SimpleGraph α :=
  .fromRel fun x y ↦ σ x = y

/-- Adjacency in the graph of a permutation. -/
@[simp]
theorem toSimpleGraph_adj : σ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (σ x = y ∨ σ y = x) :=
  SimpleGraph.fromRel_adj _ x y

instance [DecidableEq α] (σ : Perm α) : DecidableRel σ.toSimpleGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ toSimpleGraph_adj

/-- The graph of the identity has no edges. -/
@[simp]
theorem toSimpleGraph_one : (1 : Perm α).toSimpleGraph = ⊥ := by
  ext x y
  simp [eq_comm]

/-- A permutation and its inverse have the same graph. -/
@[simp]
theorem toSimpleGraph_inv (σ : Perm α) : σ⁻¹.toSimpleGraph = σ.toSimpleGraph := by
  ext x y
  simp only [toSimpleGraph_adj, inv_eq_iff_eq]
  grind

/-- A point is adjacent to its image exactly when it is moved. -/
theorem toSimpleGraph_adj_apply : σ.toSimpleGraph.Adj x (σ x) ↔ σ x ≠ x := by
  simp [eq_comm]

/-- The graph of `σ` is contained in `G` exactly when `σ` sends every point that it moves to a
neighbour. -/
theorem toSimpleGraph_le_iff {G : SimpleGraph α} :
    σ.toSimpleGraph ≤ G ↔ ∀ x, σ x ≠ x → G.Adj x (σ x) := by
  refine ⟨fun h x hx ↦ h (toSimpleGraph_adj_apply.mpr hx), fun h x y hxy ↦ ?_⟩
  obtain ⟨hne, rfl | rfl⟩ := toSimpleGraph_adj.mp hxy
  · exact h x hne.symm
  · exact (h y hne).symm

/-- The neighbours of `x` are its image and its preimage, unless `x` is fixed. -/
theorem neighborSet_toSimpleGraph (σ : Perm α) (x : α) :
    σ.toSimpleGraph.neighborSet x = {σ x, σ⁻¹ x} \ {x} := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, toSimpleGraph_adj, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, eq_inv_iff_eq]
  tauto

/-- The points on the edges of the graph of `σ` are the points moved by `σ`. -/
@[simp]
theorem mem_support_toSimpleGraph : x ∈ σ.toSimpleGraph.support ↔ σ x ≠ x := by
  refine ⟨fun ⟨y, hxy⟩ hx ↦ ?_, fun hx ↦ ⟨σ x, toSimpleGraph_adj_apply.mpr hx⟩⟩
  obtain ⟨hne, h | h⟩ := toSimpleGraph_adj.mp hxy
  · exact hne (hx.symm.trans h)
  · exact hne (σ.injective (hx.trans h.symm))

/-- An isomorphism of graphs carries the permutations with the first graph to those with the
second. -/
theorem toSimpleGraph_permCongr_eq_iff {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    (φ.toEquiv.permCongr σ).toSimpleGraph = H ↔ σ.toSimpleGraph = G := by
  have h (x y : α) :
      (φ.toEquiv.permCongr σ).toSimpleGraph.Adj (φ x) (φ y) ↔ σ.toSimpleGraph.Adj x y := by
    have h (z : α) : φ.toEquiv.permCongr σ (φ z) = φ (σ z) := by
      rw [Equiv.permCongr_apply]
      exact congrArg (φ <| σ ·) (φ.symm_apply_apply z)
    simp only [toSimpleGraph_adj, h, φ.injective.eq_iff, ne_eq]
  refine ⟨fun hH ↦ ?_, fun hG ↦ ?_⟩
  · ext x y
    rw [← h, hH, φ.map_adj_iff]
  · ext x y
    obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [h, hG, φ.map_adj_iff]

/-- Two points are joined by a walk in the graph of `σ` exactly when they lie in the same cycle
of `σ`. -/
@[simp]
theorem reachable_toSimpleGraph_iff : σ.toSimpleGraph.Reachable x y ↔ σ.SameCycle x y := by
  have hstep (z : α) : σ.toSimpleGraph.Reachable z (σ z) := by
    by_cases hz : σ z = z
    · rw [hz]
    · exact (toSimpleGraph_adj_apply.mpr hz).reachable
  constructor
  · refine fun h ↦ Quotient.exact (s := SameCycle.setoid σ) (h.apply_eq_apply fun a b hab ↦ ?_)
    obtain ⟨-, rfl | rfl⟩ := toSimpleGraph_adj.mp hab
    · exact Quotient.sound (sameCycle_apply_right.mpr .rfl)
    · exact Quotient.sound (sameCycle_apply_left.mpr .rfl)
  · exact fun h ↦ SimpleGraph.ConnectedComponent.exact <|
      h.apply_eq_of_apply_eq (f := σ.toSimpleGraph.connectedComponentMk) fun z ↦
        (SimpleGraph.ConnectedComponent.sound (hstep z)).symm

/-- The graph of `σ` has as many components as `σ` has orbits, fixed points included. -/
theorem natCard_connectedComponent_toSimpleGraph (σ : Perm α) :
    Nat.card σ.toSimpleGraph.ConnectedComponent = orbitCount σ := by
  rw [orbitCount_def]
  exact Nat.card_congr (Quotient.congrRight (r := σ.toSimpleGraph.reachableSetoid)
    fun _ _ ↦ reachable_toSimpleGraph_iff)

/-- If two permutations have the same graph and agree at a point, they agree at its image. -/
private theorem apply_apply_eq_of_toSimpleGraph_eq (h : τ.toSimpleGraph = σ.toSimpleGraph)
    (hx : τ x = σ x) : τ (σ x) = σ (σ x) := by
  have hadj (y : α) := iff_of_eq (congrArg (·.Adj (σ x) y) h)
  simp only [toSimpleGraph_adj] at hadj
  -- The neighbours of `σ x` other than `x` are `σ (σ x)` and `τ (σ x)`.
  have h₁ := hadj (σ (σ x))
  have h₂ := hadj (τ (σ x))
  have hτ := τ.injective.eq_iff (a := σ (σ x)) (b := x)
  have hτ' := τ.injective.eq_iff (a := σ x) (b := x)
  have hσ := σ.injective.eq_iff (a := τ (σ x)) (b := x)
  have hσ' := σ.injective.eq_iff (a := τ (σ x)) (b := σ x)
  grind

/-- **A connected graph determines a permutation up to inversion.** Two permutations with
the same connected graph are equal or inverse to each other. -/
theorem eq_or_eq_inv_of_toSimpleGraph_eq (h : τ.toSimpleGraph = σ.toSimpleGraph)
    (hσ : σ.toSimpleGraph.Preconnected) : τ = σ ∨ τ = σ⁻¹ := by
  by_cases hx : ∃ x, τ x = σ x
  · -- Agreement at one point propagates along the cycle, which is everything.
    obtain ⟨x, hx⟩ := hx
    have hstep (z : α) : (τ (σ z) = σ (σ z)) = (τ z = σ z) := by
      refine propext ⟨fun hz ↦ ?_, apply_apply_eq_of_toSimpleGraph_eq h⟩
      -- Backwards, `τ⁻¹` and `σ⁻¹` agree at `σ (σ z)`, hence at its image `σ z` under `σ⁻¹`.
      have : τ⁻¹ (σ z) = z := by
        simpa using apply_apply_eq_of_toSimpleGraph_eq (τ := τ⁻¹) (σ := σ⁻¹) (x := σ (σ z))
          (by simpa using h) (inv_eq_iff_eq.mpr (by simp [hz]))
      exact (inv_eq_iff_eq.mp this).symm
    refine .inl (Equiv.ext fun y ↦ ?_)
    exact ((reachable_toSimpleGraph_iff.mp (hσ x y)).apply_eq_of_apply_eq
      (f := fun z ↦ τ z = σ z) hstep).mp hx
  · -- Otherwise `τ` sends every point to its other neighbour.
    push Not at hx
    refine .inr (Equiv.ext fun x ↦ ?_)
    have hmoved : τ x ≠ x := by
      rw [← mem_support_toSimpleGraph, h, mem_support_toSimpleGraph]
      intro hσx
      have hτx : x ∉ τ.toSimpleGraph.support := by simp [h, hσx]
      rw [mem_support_toSimpleGraph, not_not] at hτx
      exact hx x (hτx.trans hσx.symm)
    have := toSimpleGraph_adj_apply.mpr hmoved
    rw [h, ← SimpleGraph.mem_neighborSet, neighborSet_toSimpleGraph] at this
    exact this.1.resolve_left (hx x)

/-- The cycle graph on `n` vertices is the graph of the rotation of `Fin n`. -/
@[simp]
theorem toSimpleGraph_finRotate (n : ℕ) :
    (finRotate n).toSimpleGraph = SimpleGraph.cycleGraph n := by
  match n with
  | 0 | 1 => exact Subsingleton.elim _ _
  | n + 2 =>
    ext u v
    rw [toSimpleGraph_adj, SimpleGraph.cycleGraph_adj, finRotate_apply, finRotate_apply,
      sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_comm (b := v), eq_comm (b := u), or_comm,
      and_iff_right_iff_imp]
    rintro (rfl | rfl) <;> simp

end Equiv.Perm

namespace SimpleGraph

/-! ### Counting the permutations with a given graph -/

/-- The cycle graph on `n` vertices is the graph of two permutations if `n ≥ 3`, the two rotations,
and of one permutation if `n ≤ 2`. -/
private theorem natCard_perm_toSimpleGraph_eq_cycleGraph (n : ℕ) :
    Nat.card {σ : Perm (Fin n) // σ.toSimpleGraph = cycleGraph n} = if 3 ≤ n then 2 else 1 := by
  have hset : {σ : Perm (Fin n) | σ.toSimpleGraph = cycleGraph n} =
      {finRotate n, (finRotate n)⁻¹} := by
    ext σ
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, ← toSimpleGraph_finRotate] at h
      exact eq_or_eq_inv_of_toSimpleGraph_eq h
        (toSimpleGraph_finRotate n ▸ preconnected_cycleGraph)
    · rintro (rfl | rfl) <;> simp [Set.mem_ofPred_eq]
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq, hset]
  split_ifs with hn
  · refine Set.ncard_pair fun h ↦ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := congrArg Fin.val (congrArg (· ((finRotate (n + 3)) 0)) h)
    simp [Fin.val_add, Nat.mod_eq_of_lt] at this
  · have : finRotate n = (finRotate n)⁻¹ := by
      match n with
      | 0 | 1 | 2 => decide
      | n + 3 => omega
    rw [← this, Set.pair_eq_singleton, Set.ncard_singleton]

variable {V : Type*} (G : SimpleGraph V)

/-- A permutation that preserves the components of `G` consists of a permutation of each
component. -/
private def permComponentsEquiv :
    fiberSubgroup G.connectedComponentMk ≃* ∀ C : G.ConnectedComponent, Perm C :=
  (fiberSubgroupMulEquivPiPerm _).trans <| .piCongrRight fun C ↦
    (Equiv.subtypeEquivRight fun x ↦ (C.mem_supp_iff x).symm).permCongrHom

private theorem permComponentsEquiv_apply_coe (σ : fiberSubgroup G.connectedComponentMk)
    (C : G.ConnectedComponent) (x : C) :
    (G.permComponentsEquiv σ C x : V) = (σ : Perm V) x :=
  congrArg Subtype.val <| fiberSubgroupMulEquivPiPerm_trans_piCongrRight_apply _
    (fun C : G.ConnectedComponent ↦ Equiv.subtypeEquivRight fun x ↦ (C.mem_supp_iff x).symm)
    σ C ⟨x, (C.mem_supp_iff x).mp x.property⟩

/-- A permutation with graph `G` preserves the components of `G`. -/
private theorem mem_fiberSubgroup_of_toSimpleGraph_eq {σ : Perm V} (hσ : σ.toSimpleGraph = G) :
    σ ∈ fiberSubgroup G.connectedComponentMk := by
  subst hσ
  exact mem_fiberSubgroup.mpr fun x ↦ ConnectedComponent.sound <|
    reachable_toSimpleGraph_iff.mpr (sameCycle_apply_left.mpr .rfl)

/-- A permutation that preserves the components of `G` has graph `G` exactly when its restriction to
each component `C` has graph `C`. -/
private theorem toSimpleGraph_eq_iff_forall_permComponentsEquiv
    (σ : fiberSubgroup G.connectedComponentMk) : (σ : Perm V).toSimpleGraph = G ↔
      ∀ C, (G.permComponentsEquiv σ C).toSimpleGraph = C.toSimpleGraph := by
  have hadj (C : G.ConnectedComponent) (x y : C) :
      (G.permComponentsEquiv σ C).toSimpleGraph.Adj x y ↔ (σ : Perm V).toSimpleGraph.Adj x y := by
    simp only [toSimpleGraph_adj, ne_eq, Subtype.ext_iff, permComponentsEquiv_apply_coe]
  refine ⟨fun h C ↦ ?_, fun h ↦ ?_⟩
  · ext x y
    rw [hadj, h, C.toSimpleGraph_adj x.property y.property]
  · ext x y
    by_cases hxy : G.connectedComponentMk y = G.connectedComponentMk x
    · have hx : x ∈ G.connectedComponentMk x := ConnectedComponent.connectedComponentMk_mem
      have hy : y ∈ G.connectedComponentMk x := (ConnectedComponent.mem_supp_iff _ y).mpr hxy
      rw [← (G.connectedComponentMk x).toSimpleGraph_adj hx hy, ← h, hadj]
    · refine iff_of_false (fun hσ ↦ hxy ?_) fun hG ↦
        hxy (ConnectedComponent.connectedComponentMk_eq_of_adj hG).symm
      obtain ⟨-, rfl | rfl⟩ := toSimpleGraph_adj.mp hσ
      · exact mem_fiberSubgroup.mp σ.property x
      · exact (mem_fiberSubgroup.mp σ.property y).symm

/-- A permutation with graph `G` consists of a permutation of each component `C` of `G` with
graph `C`. -/
private def toSimpleGraphEqEquivPi : {σ : Perm V // σ.toSimpleGraph = G} ≃
    ∀ C : G.ConnectedComponent, {τ : Perm C // τ.toSimpleGraph = C.toSimpleGraph} :=
  (Equiv.subtypeSubtypeEquivSubtype G.mem_fiberSubgroup_of_toSimpleGraph_eq).symm.trans <|
    (G.permComponentsEquiv.toEquiv.subtypeEquiv
      G.toSimpleGraph_eq_iff_forall_permComponentsEquiv).trans Equiv.subtypePiEquivPi

/-- **The permutations with a given graph.** If every component of a finite graph `G` is isomorphic
to a cycle graph, single vertices and single edges included, then `G` is the graph of `2 ^ z`
permutations, where `z` is the number of components that are cycles on at least three vertices: each
of these can be traversed in two directions. -/
theorem natCard_perm_toSimpleGraph_eq [Finite V]
    (hG : ∀ C : G.ConnectedComponent, ∃ n, Nonempty (C.toSimpleGraph ≃g cycleGraph n)) :
    Nat.card {σ : Perm V // σ.toSimpleGraph = G} =
      2 ^ Nat.card {C : G.ConnectedComponent //
        ∃ n, 3 ≤ n ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph n)} := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  have hcard (C : G.ConnectedComponent) :
      Nat.card {τ : Perm C // τ.toSimpleGraph = C.toSimpleGraph} =
        if ∃ n, 3 ≤ n ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph n) then 2 else 1 := by
    obtain ⟨n, ⟨φ⟩⟩ := hG C
    rw [Nat.card_congr (φ.toEquiv.permCongr.subtypeEquiv (q := (·.toSimpleGraph = cycleGraph n))
      fun σ ↦ (toSimpleGraph_permCongr_eq_iff φ).symm), natCard_perm_toSimpleGraph_eq_cycleGraph]
    refine if_congr ⟨fun hn ↦ ⟨n, hn, ⟨φ⟩⟩, ?_⟩ rfl rfl
    rintro ⟨m, hm, ⟨ψ⟩⟩
    rwa [Fin.equiv_iff_eq.mp ⟨φ.symm.toEquiv.trans ψ.toEquiv⟩]
  rw [Nat.card_congr G.toSimpleGraphEqEquivPi, Nat.card_pi, Finset.prod_congr rfl fun C _ ↦ hcard C,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end SimpleGraph
