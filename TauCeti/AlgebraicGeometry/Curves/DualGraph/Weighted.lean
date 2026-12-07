/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Incidence
public import TauCeti.LinearAlgebra.LatticePairing.Basic

/-!
# Weighted graphs and their discriminant groups

A *weighted graph* `TauCeti.WeightedGraph V E` is a multigraph with vertices `V`, edges `E`,
ends `src tgt : E → V` and a positive integral *thickness* on every edge. Loops and parallel
edges are allowed. The motivating example is the dual graph of the special fibre of a
semistable curve over a discrete valuation ring, in which a node with local equation
`xy = π^m` is an edge of thickness `m`.

Its integral first homology `TauCeti.WeightedGraph.H1` is the cycle lattice of the underlying
multigraph, and its *Gram map* `TauCeti.WeightedGraph.gram` is the restriction to `H1` of the
edge form `(c, d) ↦ ∑ₑ thickness e · c e · d e`, viewed as a lattice pairing of `H1` with
itself. Since thicknesses are positive, the form is positive definite (`gram_self_pos`) and the
Gram map is injective (`gram_injective`). When there are finitely many edges, `H1` is free of
finite rank, so the Gram map is a nondegenerate lattice pairing
(`TauCeti.WeightedGraph.isNondegenerate_gram`): its cokernel, the *discriminant group*
`G.gram.componentGroup = Hom(H1, ℤ) / gram(H1)`, is finite. For the graph of a semistable curve
the Gram map is the monodromy pairing of its Jacobian, and the discriminant group is the
geometric component group of the Néron model of the Jacobian.

For a loop of thickness `n` (`TauCeti.WeightedGraph.loop n`), the dual graph of the nodal
special fibre of a Tate curve with parameter of valuation `n`, `H1` is all of `ℤ`, the Gram map
is multiplication by `n` and the discriminant group has `n` elements
(`TauCeti.WeightedGraph.natCard_componentGroup_loop`).

The *bipartite double* `TauCeti.WeightedGraph.bipartiteDouble` has two copies `V ⊕ V` of the
vertices, the same edges and thicknesses, and sends every edge from the first copy of its source
to the second copy of its target. A chain is a cycle of the double exactly when both of its
endpoint pushforwards vanish separately (`TauCeti.WeightedGraph.mem_bipartiteDouble_H1`). This is
not the first homology of the original graph: the bipartite double of a loop has no cycles
(`TauCeti.WeightedGraph.H1_bipartiteDouble_loop`).

## References

* A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, §§12.3–12.5.
* A. Hatcher, *Algebraic Topology*, §2.2 (cellular boundaries of a graph).
-/

public section

namespace TauCeti

universe u v

/-- A multigraph presentation with positive integral edge thicknesses: vertices `V`,
edges `E`, ends `src tgt : E → V`, and a thickness on every edge. Loops and parallel edges are
allowed. -/
@[ext]
structure WeightedGraph (V : Type u) (E : Type v) where
  /-- The source of an edge. -/
  src : E → V
  /-- The target of an edge. -/
  tgt : E → V
  /-- The thickness of an edge: `m` for a node with local equation `xy = π^m`. -/
  thickness : E → ℕ+

namespace WeightedGraph

variable {V : Type u} {E : Type v} (G : WeightedGraph V E)

/-- The integral first homology `H₁(Γ, ℤ)` of a weighted graph: the edge chains with zero signed
incidence boundary. -/
noncomputable def H1 : Submodule ℤ (E →₀ ℤ) :=
  DualGraph.cycleLattice G.src G.tgt

theorem H1_def : G.H1 = DualGraph.cycleLattice G.src G.tgt :=
  (rfl)

@[simp] theorem mem_H1_iff (c : E →₀ ℤ) :
    c ∈ G.H1 ↔ DualGraph.boundary G.src G.tgt c = 0 :=
  DualGraph.mem_cycleLattice_iff _ _ c

/-- The Gram map of a weighted graph: the edge form with the thicknesses as lengths, restricted
to the first homology and viewed as a lattice pairing of `H1` with itself. -/
noncomputable def gram : LatticePairing G.H1 G.H1 :=
  (DualGraph.edgeForm fun e => (G.thickness e : ℕ)).restrict G.H1

@[simp] theorem gram_apply (x y : G.H1) :
    G.gram x y = DualGraph.edgeForm (fun e => (G.thickness e : ℕ)) x y :=
  (rfl)

/-- The Gram map is symmetric: it is its own transpose. -/
@[simp] theorem flip_gram : G.gram.flip = G.gram := by
  ext x y
  simp [DualGraph.edgeForm_symm]

/-- The Gram map is positive definite. -/
theorem gram_self_pos {x : G.H1} (hx : x ≠ 0) : 0 < G.gram x x := by
  rw [gram_apply]
  exact DualGraph.edgeForm_self_pos _ (fun e => (G.thickness e).pos)
    (by simpa using hx)

/-- The Gram map is injective, without any finiteness assumption. -/
theorem gram_injective : Function.Injective G.gram := by
  intro x y h
  by_contra hxy
  have := G.gram_self_pos (sub_ne_zero.mpr hxy)
  rw [map_sub G.gram x y, h, sub_self, LinearMap.zero_apply] at this
  exact lt_irrefl 0 this

/-- With finitely many edges, the Gram map is a nondegenerate lattice pairing: the discriminant
group `G.gram.componentGroup` is finite. -/
instance isNondegenerate_gram [Finite E] : G.gram.IsNondegenerate :=
  LatticePairing.IsNondegenerate.of_injective G.gram_injective rfl

/-! ### A loop -/

/-- One vertex with one loop of thickness `n`: the dual graph of the nodal special fibre of a
Tate curve whose parameter has valuation `n`. -/
def loop (n : ℕ+) : WeightedGraph Unit Unit where
  src _ := ()
  tgt _ := ()
  thickness _ := n

@[simp] theorem loop_src (n : ℕ+) (e : Unit) : (loop n).src e = () :=
  (rfl)

@[simp] theorem loop_tgt (n : ℕ+) (e : Unit) : (loop n).tgt e = () :=
  (rfl)

@[simp] theorem loop_thickness (n : ℕ+) (e : Unit) : (loop n).thickness e = n :=
  (rfl)

/-- Every chain on a loop is a cycle. -/
@[simp] theorem H1_loop (n : ℕ+) : (loop n).H1 = ⊤ := by
  ext c
  simp [DualGraph.boundary_apply, Subsingleton.elim (loop n).tgt (loop n).src]

/-- The first homology of a loop is `ℤ`, through the coefficient of the loop. -/
noncomputable def loopH1Equiv (n : ℕ+) : (loop n).H1 ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofTop _ (H1_loop n)).trans (Finsupp.uniqueLinearEquiv ℤ ℤ ())

@[simp] theorem loopH1Equiv_apply (n : ℕ+) (x : (loop n).H1) : loopH1Equiv n x = x.val () :=
  (rfl)

/-- On a loop of thickness `n` the Gram map is the rank-one pairing `(y, x) ↦ n y x`. -/
theorem rankOne_loopH1Equiv (n : ℕ+) (y x : (loop n).H1) :
    LatticePairing.rankOne n (loopH1Equiv n y) (loopH1Equiv n x) = (loop n).gram y x := by
  rw [gram_apply, DualGraph.edgeForm_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

/-- The discriminant group of a loop of thickness `n` has `n` elements: it is `ℤ / n`. -/
theorem natCard_componentGroup_loop (n : ℕ+) :
    Nat.card (loop n).gram.componentGroup = n := by
  rw [Nat.card_congr (LatticePairing.componentGroupEquiv (loopH1Equiv n) (loopH1Equiv n)
    (rankOne_loopH1Equiv n)).toEquiv, LatticePairing.natCard_componentGroup_rankOne]
  simp

/-! ### The bipartite double -/

/-- The bipartite double of a weighted graph: two copies `V ⊕ V` of the vertices, the same edges
and thicknesses, every edge running from the first copy of its source to the second copy of its
target. It is an oriented multigraph analogue of Mathlib's `SimpleGraph.bipartiteDoubleCover`,
with one edge, not two, for every edge of the original graph. -/
def bipartiteDouble : WeightedGraph (V ⊕ V) E where
  src := Sum.inl ∘ G.src
  tgt := Sum.inr ∘ G.tgt
  thickness := G.thickness

@[simp] theorem bipartiteDouble_src : G.bipartiteDouble.src = Sum.inl ∘ G.src :=
  (rfl)

@[simp] theorem bipartiteDouble_tgt : G.bipartiteDouble.tgt = Sum.inr ∘ G.tgt :=
  (rfl)

@[simp] theorem bipartiteDouble_thickness : G.bipartiteDouble.thickness = G.thickness :=
  (rfl)

/-- A chain is a cycle of the bipartite double exactly when its pushforwards along the sources
and along the targets both vanish. -/
theorem mem_bipartiteDouble_H1 (c : E →₀ ℤ) :
    c ∈ G.bipartiteDouble.H1 ↔ c.mapDomain G.src = 0 ∧ c.mapDomain G.tgt = 0 := by
  rw [H1_def, DualGraph.mem_cycleLattice_iff_mapDomain_eq, bipartiteDouble_src,
    bipartiteDouble_tgt, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp]
  constructor
  · intro h
    constructor
    · ext v
      simpa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp : Sum.inl v ∉ Set.range Sum.inr)] using
        congrArg (· (Sum.inl v)) h
    · ext v
      simpa [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp : Sum.inr v ∉ Set.range Sum.inl)] using
        congrArg (· (Sum.inr v)) h.symm
  · rintro ⟨hs, ht⟩
    simp [hs, ht]

/-- The bipartite double of a loop has no cycles, although every chain on the loop itself is a
cycle. -/
theorem H1_bipartiteDouble_loop (n : ℕ+) : (loop n).bipartiteDouble.H1 = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [mem_bipartiteDouble_H1] at hc
  rw [Submodule.mem_bot, ← Finsupp.mapDomain_injective (f := (loop n).src)
    (fun _ _ _ => rfl) |>.eq_iff, hc.1, Finsupp.mapDomain_zero]

end WeightedGraph

end TauCeti
