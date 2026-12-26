/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Incidence
public import TauCeti.LinearAlgebra.LatticePairing.Basic
import TauCeti.Data.Finsupp.Sum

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
geometric component group of the Néron model of the Jacobian. Lattice maps `a : G.H1 → H.H1` and
`b : H.H1 → G.H1` that are adjoint for the Gram maps (`LinearMap.IsAdjointPair G.gram H.gram a b`)
induce a map of discriminant groups `TauCeti.LatticePairing.componentGroupMap`, precomposition
with `b`.

An *isomorphism* `TauCeti.WeightedGraph.Iso G G'` of weighted graphs consists of bijections of
the edges and of the vertices preserving both ends and the thickness of every edge. Relabelling
the edges of a cycle along it is an isometry of first homologies for the Gram maps
(`TauCeti.WeightedGraph.Iso.H1Equiv`, `TauCeti.WeightedGraph.Iso.gram_H1Equiv`), so it induces an
isomorphism of discriminant groups (`TauCeti.WeightedGraph.Iso.componentGroupEquiv`); both are
compatible with identities, inverses and composites.

For a loop of thickness `n` (`TauCeti.WeightedGraph.loop n`), the dual graph of the nodal
special fibre of a Tate curve with parameter of valuation `n`, `H1` is all of `ℤ`, the Gram map
is multiplication by `n` and the discriminant group has `n` elements
(`TauCeti.WeightedGraph.natCard_componentGroup_loop`). Loops of different thicknesses are not
isomorphic (`TauCeti.WeightedGraph.nonempty_iso_loop_iff`).

The *bipartite double* `TauCeti.WeightedGraph.bipartiteDouble` has two copies `V ⊕ V` of the
vertices, the same edges and thicknesses, and sends every edge from the first copy of its source
to the second copy of its target. A chain is a cycle of the double exactly when both of its
endpoint pushforwards vanish separately (`TauCeti.WeightedGraph.mem_bipartiteDouble_H1`). This is
not the first homology of the original graph: the bipartite double of a loop has no cycles
(`TauCeti.WeightedGraph.H1_bipartiteDouble_loop`). An isomorphism of weighted graphs induces an
isomorphism of their bipartite doubles preserving the two copies of the vertices
(`TauCeti.WeightedGraph.Iso.bipartiteDouble`), compatibly with identities, inverses and
composites.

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

/-! ### Isomorphisms -/

/-- An isomorphism of weighted graphs: bijections of the edges and of the vertices which preserve
both ends and the thickness of every edge. -/
@[ext]
structure Iso {V' : Type*} {E' : Type*} (G : WeightedGraph V E) (G' : WeightedGraph V' E') where
  /-- The bijection of edges. -/
  edgeEquiv : E ≃ E'
  /-- The bijection of vertices. -/
  vertexEquiv : V ≃ V'
  /-- The source of the image of an edge is the image of its source. -/
  src_edgeEquiv (e : E) : G'.src (edgeEquiv e) = vertexEquiv (G.src e)
  /-- The target of the image of an edge is the image of its target. -/
  tgt_edgeEquiv (e : E) : G'.tgt (edgeEquiv e) = vertexEquiv (G.tgt e)
  /-- The thickness of an edge is preserved. -/
  thickness_edgeEquiv (e : E) : G'.thickness (edgeEquiv e) = G.thickness e

attribute [simp] Iso.src_edgeEquiv Iso.tgt_edgeEquiv Iso.thickness_edgeEquiv

namespace Iso

variable {V' V'' E' E'' : Type*} {G} {G' : WeightedGraph V' E'} {G'' : WeightedGraph V'' E''}

/-- The identity isomorphism of a weighted graph. -/
def refl (G : WeightedGraph V E) : G.Iso G where
  edgeEquiv := .refl E
  vertexEquiv := .refl V
  src_edgeEquiv _ := rfl
  tgt_edgeEquiv _ := rfl
  thickness_edgeEquiv _ := rfl

@[simp] theorem refl_edgeEquiv (G : WeightedGraph V E) : (refl G).edgeEquiv = .refl E :=
  (rfl)

@[simp] theorem refl_vertexEquiv (G : WeightedGraph V E) : (refl G).vertexEquiv = .refl V :=
  (rfl)

/-- The inverse of an isomorphism of weighted graphs. -/
def symm (f : G.Iso G') : G'.Iso G where
  edgeEquiv := f.edgeEquiv.symm
  vertexEquiv := f.vertexEquiv.symm
  src_edgeEquiv e := by
    rw [Equiv.eq_symm_apply, ← f.src_edgeEquiv, Equiv.apply_symm_apply]
  tgt_edgeEquiv e := by
    rw [Equiv.eq_symm_apply, ← f.tgt_edgeEquiv, Equiv.apply_symm_apply]
  thickness_edgeEquiv e := by
    rw [← f.thickness_edgeEquiv, Equiv.apply_symm_apply]

@[simp] theorem symm_edgeEquiv (f : G.Iso G') : f.symm.edgeEquiv = f.edgeEquiv.symm :=
  (rfl)

@[simp] theorem symm_vertexEquiv (f : G.Iso G') : f.symm.vertexEquiv = f.vertexEquiv.symm :=
  (rfl)

/-- The composite of two isomorphisms of weighted graphs. -/
def trans (f : G.Iso G') (g : G'.Iso G'') : G.Iso G'' where
  edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  src_edgeEquiv e := by simp
  tgt_edgeEquiv e := by simp
  thickness_edgeEquiv e := by simp

@[simp] theorem trans_edgeEquiv (f : G.Iso G') (g : G'.Iso G'') :
    (f.trans g).edgeEquiv = f.edgeEquiv.trans g.edgeEquiv :=
  (rfl)

@[simp] theorem trans_vertexEquiv (f : G.Iso G') (g : G'.Iso G'') :
    (f.trans g).vertexEquiv = f.vertexEquiv.trans g.vertexEquiv :=
  (rfl)

/-- Relabelling the edges along an isomorphism carries the first homology onto the first
homology. -/
theorem map_H1 (f : G.Iso G') :
    G.H1.map (Finsupp.domLCongr (R := ℤ) f.edgeEquiv).toLinearMap = G'.H1 :=
  DualGraph.map_domLCongr_cycleLattice _ _ f.src_edgeEquiv f.tgt_edgeEquiv

/-- The isomorphism of first homologies induced by an isomorphism of weighted graphs: relabelling
the edges of a cycle. -/
noncomputable def H1Equiv (f : G.Iso G') : G.H1 ≃ₗ[ℤ] G'.H1 :=
  (Finsupp.domLCongr f.edgeEquiv).ofSubmodules _ _ f.map_H1

@[simp] theorem coe_H1Equiv_apply (f : G.Iso G') (x : G.H1) :
    (f.H1Equiv x : E' →₀ ℤ) = Finsupp.domLCongr (R := ℤ) f.edgeEquiv x :=
  (rfl)

/-- An isomorphism of weighted graphs is an isometry of the Gram maps. -/
theorem gram_H1Equiv (f : G.Iso G') (x y : G.H1) :
    G'.gram (f.H1Equiv x) (f.H1Equiv y) = G.gram x y := by
  rw [gram_apply, gram_apply, coe_H1Equiv_apply, coe_H1Equiv_apply, DualGraph.edgeForm_domLCongr]
  congr 3
  ext e
  simp

@[simp] theorem H1Equiv_refl : (Iso.refl G).H1Equiv = LinearEquiv.refl ℤ G.H1 := by
  ext x
  simp

@[simp] theorem H1Equiv_symm (f : G.Iso G') : f.symm.H1Equiv = f.H1Equiv.symm := by
  ext x : 1
  rw [LinearEquiv.eq_symm_apply]
  ext e
  simp

@[simp] theorem H1Equiv_trans (f : G.Iso G') (g : G'.Iso G'') :
    (f.trans g).H1Equiv = f.H1Equiv.trans g.H1Equiv := by
  ext x e
  simp

/-- The isomorphism of discriminant groups induced by an isomorphism of weighted graphs. -/
noncomputable def componentGroupEquiv (f : G.Iso G') :
    G.gram.componentGroup ≃ₗ[ℤ] G'.gram.componentGroup :=
  LatticePairing.componentGroupEquiv f.H1Equiv f.H1Equiv f.gram_H1Equiv

@[simp] theorem componentGroupEquiv_mk (f : G.Iso G') (a : G.H1 →ₗ[ℤ] ℤ) :
    f.componentGroupEquiv (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (a ∘ₗ f.H1Equiv.symm.toLinearMap) :=
  LatticePairing.componentGroupEquiv_mk _ _ _ a

@[simp] theorem componentGroupEquiv_refl :
    (Iso.refl G).componentGroupEquiv = LinearEquiv.refl ℤ G.gram.componentGroup := by
  ext a : 1
  induction a using Submodule.Quotient.induction_on
  simp

@[simp] theorem componentGroupEquiv_symm (f : G.Iso G') :
    f.symm.componentGroupEquiv = f.componentGroupEquiv.symm := by
  ext a : 1
  rw [LinearEquiv.eq_symm_apply]
  induction a using Submodule.Quotient.induction_on
  simp [LinearMap.comp_assoc]

@[simp] theorem componentGroupEquiv_trans (f : G.Iso G') (g : G'.Iso G'') :
    (f.trans g).componentGroupEquiv = f.componentGroupEquiv.trans g.componentGroupEquiv := by
  ext a : 1
  induction a using Submodule.Quotient.induction_on
  simp [LinearMap.comp_assoc]

/-- The isomorphism of discriminant groups induced by an isomorphism of weighted graphs
intertwines the maps induced by endomorphisms of the first homologies which its isometry of first
homologies intertwines. -/
theorem componentGroupEquiv_comp_componentGroupMap (f : G.Iso G') {b : Module.End ℤ G.H1}
    {b' : Module.End ℤ G'.H1}
    (hb : LinearMap.range G.gram ≤ (LinearMap.range G.gram).comap b.dualMap)
    (hb' : LinearMap.range G'.gram ≤ (LinearMap.range G'.gram).comap b'.dualMap)
    (h : f.H1Equiv.toLinearMap ∘ₗ b = b' ∘ₗ f.H1Equiv.toLinearMap) :
    f.componentGroupEquiv.toLinearMap ∘ₗ LatticePairing.componentGroupMap b hb =
      LatticePairing.componentGroupMap b' hb' ∘ₗ f.componentGroupEquiv.toLinearMap :=
  LatticePairing.componentGroupEquiv_comp_componentGroupMap _ _ _ hb hb' h

end Iso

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

/-- Two loops are isomorphic exactly when they have the same thickness. A bijection of a loop of
thickness `m` onto a loop of thickness `n ≠ m` is not an isomorphism: their discriminant groups
have different orders. -/
theorem nonempty_iso_loop_iff {m n : ℕ+} : Nonempty ((loop m).Iso (loop n)) ↔ m = n :=
  ⟨fun ⟨f⟩ => by simpa using (f.thickness_edgeEquiv ()).symm, by rintro rfl; exact ⟨Iso.refl _⟩⟩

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
    bipartiteDouble_tgt, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp,
    Finsupp.mapDomain_inl_eq_mapDomain_inr_iff]

/-- An isomorphism of weighted graphs induces an isomorphism of their bipartite doubles, acting by
the same bijection on each of the two copies of the vertices; in particular it preserves each of
the two labelled families of vertices. -/
def Iso.bipartiteDouble {V' E' : Type*} {G' : WeightedGraph V' E'} (f : G.Iso G') :
    G.bipartiteDouble.Iso G'.bipartiteDouble where
  edgeEquiv := f.edgeEquiv
  vertexEquiv := Equiv.sumCongr f.vertexEquiv f.vertexEquiv
  src_edgeEquiv e := by simp
  tgt_edgeEquiv e := by simp
  thickness_edgeEquiv e := by simp

@[simp] theorem Iso.bipartiteDouble_edgeEquiv {V' E' : Type*} {G' : WeightedGraph V' E'}
    (f : G.Iso G') : f.bipartiteDouble.edgeEquiv = f.edgeEquiv :=
  (rfl)

@[simp] theorem Iso.bipartiteDouble_vertexEquiv {V' E' : Type*} {G' : WeightedGraph V' E'}
    (f : G.Iso G') :
    f.bipartiteDouble.vertexEquiv = Equiv.sumCongr f.vertexEquiv f.vertexEquiv :=
  (rfl)

@[simp] theorem Iso.bipartiteDouble_refl : (Iso.refl G).bipartiteDouble = Iso.refl _ :=
  Iso.ext rfl Equiv.sumCongr_refl

@[simp] theorem Iso.bipartiteDouble_symm {V' E' : Type*} {G' : WeightedGraph V' E'}
    (f : G.Iso G') : f.symm.bipartiteDouble = f.bipartiteDouble.symm :=
  Iso.ext rfl (Equiv.sumCongr_symm _ _).symm

@[simp] theorem Iso.bipartiteDouble_trans {V' V'' E' E'' : Type*} {G' : WeightedGraph V' E'}
    {G'' : WeightedGraph V'' E''} (f : G.Iso G') (g : G'.Iso G'') :
    (f.trans g).bipartiteDouble = f.bipartiteDouble.trans g.bipartiteDouble :=
  Iso.ext rfl (Equiv.sumCongr_trans _ _ _ _).symm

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
