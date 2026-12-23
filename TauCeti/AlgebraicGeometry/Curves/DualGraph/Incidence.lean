/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basic
public import TauCeti.Combinatorics.Graph.Serre.OfEnds

import Mathlib.Tactic.Ring

/-!
# Signed incidence and the edge form of a dual graph

Let `src tgt : E → V` be the two ends of the edges of a multigraph, for instance the dual graph
of a nodal curve, whose vertices are the components of the normalization, whose edges are the
nodes, and whose ends are `G.endpoint e 0` and `G.endpoint e 1` for `G : TauCeti.DualGraph ι`.
Loops and parallel edges are retained, and neither the vertices nor the edges need to be finite.

* The *boundary* `TauCeti.DualGraph.boundary src tgt : (E →₀ ℤ) → (V →₀ ℤ)` is the signed
  incidence map `δ_e ↦ δ_{tgt e} - δ_{src e}`: the cellular boundary of the graph as a
  one-dimensional cell complex. It is the difference of the two endpoint pushforwards
  (`TauCeti.DualGraph.boundary_apply`).
* The *cycle lattice* `TauCeti.DualGraph.cycleLattice src tgt` is its kernel, the integral first
  homology `H₁(Γ, ℤ)` of the graph in the coordinates of the actual edges. A chain is a cycle
  exactly when its two endpoint pushforwards agree
  (`TauCeti.DualGraph.mem_cycleLattice_iff_mapDomain_eq`).
* The *edge form* `TauCeti.DualGraph.edgeForm len` is the diagonal form
  `(c, d) ↦ ∑ₑ len e · c e · d e` with arbitrary lengths `len : E → ℕ`. It is symmetric, unchanged
  when the sign of one coordinate is reversed in both arguments, and positive definite when every
  length is positive (`TauCeti.DualGraph.edgeForm_self_pos`). Unlike the pairing
  `Graph.edgePairing`, which divides by rational lengths over a field, it is integral, so its
  restriction to the cycle lattice is an integral lattice pairing.

Relabelling the edges and the vertices by bijections compatible with the ends commutes with the
boundary (`TauCeti.DualGraph.boundary_comp_domLCongr`) and carries cycle lattices onto each other
(`TauCeti.DualGraph.map_domLCongr_cycleLattice`); relabelling the edges turns an edge form into
the edge form with the relabelled lengths (`TauCeti.DualGraph.edgeForm_domLCongr`).

The Serre graph `TauCeti.SerreGraph.ofEnds src tgt`, with darts `E × Bool`, has as positive darts
the pairs `(e, true)`. Transported along the bijection of edges with positive darts, its signed
incidence boundary is `boundary src tgt` (`TauCeti.DualGraph.incidenceBoundary_comp_domLCongr`)
and its cycle lattice is `cycleLattice src tgt` (`TauCeti.DualGraph.map_cycleLattice`). The
cycle bases and rank formulas for Serre graphs therefore apply to dual graphs.

For a semistable curve over a discrete valuation ring, with `len e` the thickness of the node
`e`, the restriction of the edge form to the cycle lattice computes the monodromy pairing of its
Jacobian, and the cokernel of the resulting Gram map is the component group of the Néron model.
These lattices are studied in `TauCeti.AlgebraicGeometry.Curves.DualGraph.Weighted`.

## References

* A. Hatcher, *Algebraic Topology*, §2.2 (cellular boundaries of a graph).
* A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, §12.
-/

public section

namespace TauCeti
namespace DualGraph

universe u v

variable {V : Type u} {E : Type v}

section Boundary

variable (src tgt : E → V)

/-- The signed incidence boundary of a multigraph with ends `src tgt : E → V`: the edge `e`
is sent to `δ_{tgt e} - δ_{src e}`, so a loop has boundary zero. -/
noncomputable def boundary : (E →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e => Finsupp.single (tgt e) 1 - Finsupp.single (src e) 1

@[simp] theorem boundary_single (e : E) (r : ℤ) :
    boundary src tgt (Finsupp.single e r) =
      r • (Finsupp.single (tgt e) 1 - Finsupp.single (src e) 1) := by
  simp [boundary]

/-- The boundary of a chain is the pushforward along the targets minus the pushforward along
the sources: incoming minus outgoing at every vertex. -/
theorem boundary_apply (c : E →₀ ℤ) :
    boundary src tgt c = c.mapDomain tgt - c.mapDomain src := by
  have : boundary src tgt = Finsupp.lmapDomain ℤ ℤ tgt - Finsupp.lmapDomain ℤ ℤ src :=
    Finsupp.lhom_ext fun e r => by simp [smul_sub]
  rw [this, LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply]

/-- The integral cycle lattice `H₁(Γ, ℤ)` of a multigraph: the chains on the edges with zero
signed incidence boundary. -/
noncomputable def cycleLattice : Submodule ℤ (E →₀ ℤ) :=
  LinearMap.ker (boundary src tgt)

theorem cycleLattice_def : cycleLattice src tgt = LinearMap.ker (boundary src tgt) :=
  (rfl)

@[simp] theorem mem_cycleLattice_iff (c : E →₀ ℤ) :
    c ∈ cycleLattice src tgt ↔ boundary src tgt c = 0 :=
  LinearMap.mem_ker

/-- A chain is a cycle exactly when its pushforwards along the sources and along the targets
agree. -/
theorem mem_cycleLattice_iff_mapDomain_eq (c : E →₀ ℤ) :
    c ∈ cycleLattice src tgt ↔ c.mapDomain src = c.mapDomain tgt := by
  rw [mem_cycleLattice_iff, boundary_apply, sub_eq_zero, eq_comm]

/-- A loop is a cycle. -/
theorem single_mem_cycleLattice {e : E} (he : src e = tgt e) (r : ℤ) :
    Finsupp.single e r ∈ cycleLattice src tgt := by
  simp [he]

/-- The difference of two parallel edges, with the same source and the same target, is a
cycle. -/
theorem single_sub_single_mem_cycleLattice {e f : E} (hsrc : src e = src f)
    (htgt : tgt e = tgt f) (r : ℤ) :
    Finsupp.single e r - Finsupp.single f r ∈ cycleLattice src tgt := by
  simp [hsrc, htgt]

/-- Transported along the bijection of edges with positive darts, the signed incidence boundary
of the Serre graph `SerreGraph.ofEnds src tgt` is `boundary src tgt`. -/
theorem incidenceBoundary_comp_domLCongr :
    (SerreGraph.ofEnds src tgt).integralCycleBoundary SerreGraph.ofEndsPositive ∘ₗ
        (Finsupp.domLCongr SerreGraph.ofEndsPositiveEquiv).toLinearMap =
      boundary src tgt :=
  -- `ofEnds` is reducible, so the generic Serre lemma is given its graph explicitly.
  Finsupp.lhom_ext fun e r => by
    simp [SerreGraph.incidenceBoundary_single (Γ := SerreGraph.ofEnds src tgt)]

/-- Transported along the bijection of edges with positive darts, the cycle lattice of the Serre
graph `SerreGraph.ofEnds src tgt` is `cycleLattice src tgt`. -/
theorem map_cycleLattice :
    (cycleLattice src tgt).map
        (Finsupp.domLCongr (R := ℤ) SerreGraph.ofEndsPositiveEquiv).toLinearMap =
      (SerreGraph.ofEnds src tgt).cycleLattice SerreGraph.ofEndsPositive := by
  rw [cycleLattice_def, ← incidenceBoundary_comp_domLCongr, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _), SerreGraph.cycleLattice_def]

section Relabel

variable {V' : Type*} {E' : Type*} {src tgt : E → V} {src' tgt' : E' → V'}

/-- Relabelling the edges along `σE` and the vertices along `σV`, compatibly with the ends,
commutes with the signed incidence boundary. -/
theorem boundary_comp_domLCongr (σE : E ≃ E') (σV : V ≃ V')
    (hsrc : ∀ e, src' (σE e) = σV (src e)) (htgt : ∀ e, tgt' (σE e) = σV (tgt e)) :
    boundary src' tgt' ∘ₗ (Finsupp.domLCongr σE).toLinearMap =
      (Finsupp.domLCongr σV).toLinearMap ∘ₗ boundary src tgt :=
  Finsupp.lhom_ext fun e r => by
    simp [hsrc, htgt, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_sub]

/-- Relabelling the edges and vertices compatibly with the ends carries the cycle lattice onto
the cycle lattice. -/
theorem map_domLCongr_cycleLattice (σE : E ≃ E') (σV : V ≃ V')
    (hsrc : ∀ e, src' (σE e) = σV (src e)) (htgt : ∀ e, tgt' (σE e) = σV (tgt e)) :
    (cycleLattice src tgt).map (Finsupp.domLCongr (R := ℤ) σE).toLinearMap =
      cycleLattice src' tgt' := by
  have h : (cycleLattice src' tgt').comap (Finsupp.domLCongr (R := ℤ) σE).toLinearMap =
      cycleLattice src tgt := by
    rw [cycleLattice_def, cycleLattice_def, ← LinearMap.ker_comp,
      boundary_comp_domLCongr σE σV hsrc htgt, LinearEquiv.ker_comp]
  rw [← h, Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _)]

end Relabel

end Boundary

section EdgeForm

variable (len : E → ℕ)

/-- The edge form `(c, d) ↦ ∑ₑ len e · c e · d e` on integral chains, with arbitrary lengths
`len : E → ℕ`; it is positive definite when every length is positive. -/
noncomputable def edgeForm : LinearMap.BilinForm ℤ (E →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e => (len e : ℤ) • FunLike.evalLinearMap ℤ (E →₀ ℤ) e

@[simp] theorem edgeForm_single_left (e : E) (r : ℤ) (d : E →₀ ℤ) :
    edgeForm len (Finsupp.single e r) d = len e * r * d e := by
  simp [edgeForm]
  ring

theorem edgeForm_apply (c d : E →₀ ℤ) :
    edgeForm len c d = c.sum fun e r => len e * r * d e := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, LinearMap.add_apply, hc, hc', Finsupp.sum_add_index'] <;> intros <;> ring
  | single e r => simp

@[simp] theorem edgeForm_single_right (c : E →₀ ℤ) (e : E) (r : ℤ) :
    edgeForm len c (Finsupp.single e r) = len e * c e * r := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, LinearMap.add_apply, hc, hc', add_apply]
    ring
  | single e' s =>
    by_cases h : e' = e
    · subst h
      simp only [edgeForm_single_left, Finsupp.single_eq_same]
    · simp [h, Ne.symm h]

/-- The edge form is symmetric. -/
theorem edgeForm_symm (c d : E →₀ ℤ) : edgeForm len c d = edgeForm len d c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, LinearMap.add_apply, hc, hc', map_add]
  | single e r =>
    rw [edgeForm_single_left, edgeForm_single_right]
    ring

/-- Reversing the sign of the coordinate of one edge in both arguments does not change the edge
form. This is the effect on the edge form of reversing the orientation of that edge. -/
theorem edgeForm_update_neg (c d : E →₀ ℤ) (e : E) :
    edgeForm len (c.update e (-c e)) (d.update e (-d e)) = edgeForm len c d := by
  classical
  simp only [Finsupp.update_eq_sub_add_single, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, edgeForm_single_left, edgeForm_single_right, Finsupp.single_eq_same]
  ring

/-- The edge form is nonnegative on the diagonal. -/
theorem edgeForm_self_nonneg (c : E →₀ ℤ) : 0 ≤ edgeForm len c c := by
  rw [edgeForm_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun e _ => by
    rw [mul_assoc]
    exact mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)

/-- With positive lengths, the edge form is positive definite. -/
theorem edgeForm_self_pos (hlen : ∀ e, 0 < len e) {c : E →₀ ℤ} (hc : c ≠ 0) :
    0 < edgeForm len c c := by
  rw [edgeForm_apply]
  refine Finset.sum_pos (fun e he => ?_) (Finsupp.support_nonempty_iff.mpr hc)
  dsimp only
  rw [mul_assoc]
  exact mul_pos (Int.natCast_pos.mpr (hlen e)) (mul_self_pos.mpr (Finsupp.mem_support_iff.mp he))

/-- Relabelling the edges along `σ` turns the edge form with lengths `len` into the edge form
with lengths `len ∘ σ`. -/
theorem edgeForm_domLCongr {E' : Type*} (σ : E ≃ E') (len : E' → ℕ) (c d : E →₀ ℤ) :
    edgeForm len (Finsupp.domLCongr (R := ℤ) σ c) (Finsupp.domLCongr (R := ℤ) σ d) =
      edgeForm (len ∘ σ) c d := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc']
  | single e r => simp

end EdgeForm

end DualGraph
end TauCeti
