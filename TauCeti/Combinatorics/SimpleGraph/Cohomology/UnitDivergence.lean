/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Map
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Relabel

/-!
# Unit divergence on a simple graph

`SimpleGraph.unitDivergence` sums an additive `1`-cochain over the darts leaving a vertex.
It uses `SimpleGraph.oneCochains` with coefficients tagged by `Multiplicative`, and commutes
with coefficient maps and relabelling. The divergence of `SimpleGraph.coboundary` is the
negative Laplacian; the inverse coboundary gives the positive Laplacian by
`SimpleGraph.lapMatrix_mulVec_apply'`.

See A. Besser, *p-adic heights and Vologodsky integration*, Definitions 4.1–4.3,
https://arxiv.org/abs/1711.06957v1.
-/

public section

open scoped BigOperators Matrix

namespace SimpleGraph

variable {V A R : Type*} (G : SimpleGraph V)

/-- The unit-length divergence of an additive cochain `c` sums its values on the outgoing
darts at each vertex `v` of a locally finite simple graph. -/
def unitDivergence [AddCommGroup A] [G.LocallyFinite]
    (c : G.oneCochains (Multiplicative A)) (v : V) : A :=
  ∑ w : G.neighborSet v, ((c : G.Dart → Multiplicative A) (G.dartOfNeighborSet v w)).toAdd

/-- At `v`, unit divergence sums `c` on the darts from `v` to each of its neighbors.

Deliberately not `@[simp]`: expanding the neighbor sum would prevent simplification by the
structural divergence rules. -/
theorem unitDivergence_apply [AddCommGroup A] [G.LocallyFinite]
    (c : G.oneCochains (Multiplicative A)) (v : V) :
    G.unitDivergence c v =
      ∑ w : G.neighborSet v, ((c : G.Dart → Multiplicative A) (G.dartOfNeighborSet v w)).toAdd := by
  rfl

/-- Unit divergence sends the product of two cochains to the sum of their divergences. -/
@[simp] theorem unitDivergence_mul [AddCommGroup A] [G.LocallyFinite]
    (c d : G.oneCochains (Multiplicative A)) :
    G.unitDivergence (c * d) = G.unitDivergence c + G.unitDivergence d := by
  funext v
  simp only [unitDivergence_apply, Pi.add_apply, Subgroup.coe_mul, Pi.mul_apply, toAdd_mul,
    Finset.sum_add_distrib]

/-- The identity cochain has zero unit divergence. -/
@[simp] theorem unitDivergence_one [AddCommGroup A] [G.LocallyFinite] :
    G.unitDivergence (1 : G.oneCochains (Multiplicative A)) = 0 := by
  funext v
  simp only [unitDivergence_apply, Subgroup.coe_one, Pi.one_apply, toAdd_one, Finset.sum_const_zero,
    Pi.zero_apply]

/-- Inverting a cochain negates its unit divergence. -/
@[simp] theorem unitDivergence_inv [AddCommGroup A] [G.LocallyFinite]
    (c : G.oneCochains (Multiplicative A)) :
    G.unitDivergence c⁻¹ = -G.unitDivergence c := by
  funext v
  simp only [unitDivergence_apply, Subgroup.coe_inv, Pi.inv_apply, toAdd_inv, Pi.neg_apply,
    Finset.sum_neg_distrib]

/-- Taking unit divergence after changing coefficients applies the coefficient homomorphism
to the original divergence. -/
@[simp] theorem unitDivergence_oneCochainsMap {B : Type*}
    [AddCommGroup A] [AddCommGroup B] [G.LocallyFinite] (f : A →+ B)
    (c : G.oneCochains (Multiplicative A)) :
    G.unitDivergence (G.oneCochainsMap f.toMultiplicative c) = f ∘ G.unitDivergence c := by
  funext v
  simp only [unitDivergence_apply, oneCochainsMap_apply, map_sum,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd]

/-- The divergence of a relabelled cochain is the original divergence composed with the
inverse vertex relabelling. -/
@[simp] theorem unitDivergence_oneCochainsRelabel {W : Type*} {H : SimpleGraph W}
    [AddCommGroup A] [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H)
    (c : G.oneCochains (Multiplicative A)) :
    H.unitDivergence (oneCochainsRelabel (Multiplicative A) e c) =
      G.unitDivergence c ∘ e.symm := by
  funext x
  obtain ⟨v, rfl⟩ := e.surjective x
  simp only [Function.comp_apply, RelIso.symm_apply_apply]
  symm
  simp only [unitDivergence_apply, oneCochainsRelabel_apply]
  refine Fintype.sum_equiv (e.mapNeighborSet v) _ _ ?_
  intro w
  have hmap : e.toHom.mapDart (G.dartOfNeighborSet v w) =
      H.dartOfNeighborSet (e v) (e.mapNeighborSet v w) :=
    e.toHom.mapDart_dartOfNeighborSet v w
  rw [← hmap, ← Hom.mapDart_comp, e.symm_toHom_comp_toHom, Hom.mapDart_id]

/-- On a finite simple graph, the unit divergence of the tail-minus-head coboundary of `f`
is the Laplacian applied to `f`. The tail-minus-head cochain is the inverse of
`SimpleGraph.coboundary`, which uses the head-minus-tail convention. -/
theorem unitDivergence_inv_coboundary_eq_lapMatrix_mulVec
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NonAssocRing R] (f : V → R) :
    G.unitDivergence (G.coboundary (Multiplicative R) (fun v ↦ Multiplicative.ofAdd (f v)))⁻¹ =
      G.lapMatrix R *ᵥ f := by
  funext v
  have hsum : (∑ w ∈ G.neighborFinset v, (f v - f w)) =
      ∑ w : G.neighborSet v, (f v - f w) :=
    Finset.sum_subtype (G.neighborFinset v) (G.mem_neighborFinset (v := v)) (fun w ↦ f v - f w)
  rw [G.lapMatrix_mulVec_apply', hsum, unitDivergence_apply]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Subgroup.coe_inv, Pi.inv_apply, coboundary_apply, inv_div, toAdd_div, toAdd_ofAdd,
    dartOfNeighborSet_toProd]

/-- On a finite simple graph, the unit divergence of the head-minus-tail coboundary of `f`
is the negative of the Laplacian applied to `f`. -/
theorem unitDivergence_coboundary_eq_neg_lapMatrix_mulVec
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NonAssocRing R] (f : V → R) :
    G.unitDivergence (G.coboundary (Multiplicative R) (fun v ↦ Multiplicative.ofAdd (f v))) =
      -(G.lapMatrix R *ᵥ f) := by
  rw [← G.unitDivergence_inv_coboundary_eq_lapMatrix_mulVec, unitDivergence_inv, neg_neg]

end SimpleGraph
