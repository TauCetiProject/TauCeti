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

`SimpleGraph.unitDivergence` is the homomorphism that sums an additive `1`-cochain over
the darts leaving a vertex.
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

/-- The unit-length divergence homomorphism sums the values of an additive cochain on the
outgoing darts at each vertex of a locally finite simple graph. -/
def unitDivergence [AddCommGroup A] [G.LocallyFinite] :
    G.oneCochains (Multiplicative A) →* Multiplicative (V → A) where
  toFun c := Multiplicative.ofAdd fun v ↦
    ∑ w : G.neighborSet v, ((c : G.Dart → Multiplicative A) (G.dartOfNeighborSet v w)).toAdd
  map_one' := Multiplicative.toAdd.injective <| funext fun v ↦ by
    simp only [toAdd_ofAdd, Subgroup.coe_one, Pi.one_apply, toAdd_one, Finset.sum_const_zero,
      Pi.zero_apply]
  map_mul' c d := Multiplicative.toAdd.injective <| funext fun v ↦ by
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, Subgroup.coe_mul, Pi.mul_apply,
      Finset.sum_add_distrib]

/-- At `v`, unit divergence sums `c` on the darts from `v` to each of its neighbors.
This is an explicit rewrite so that simplification keeps the divergence of an opaque cochain
in bundled form. -/
theorem unitDivergence_eq_sum [AddCommGroup A] [G.LocallyFinite]
    (c : G.oneCochains (Multiplicative A)) (v : V) :
    (G.unitDivergence c).toAdd v =
      ∑ w : G.neighborSet v, ((c : G.Dart → Multiplicative A) (G.dartOfNeighborSet v w)).toAdd := by
  rfl

/-- Taking unit divergence after changing coefficients applies the coefficient homomorphism
to the original divergence. -/
@[simp] theorem unitDivergence_oneCochainsMap {B : Type*}
    [AddCommGroup A] [AddCommGroup B] [G.LocallyFinite] (f : A →+ B)
    (c : G.oneCochains (Multiplicative A)) :
    (G.unitDivergence (G.oneCochainsMap f.toMultiplicative c)).toAdd =
      f ∘ (G.unitDivergence c).toAdd := by
  funext v
  simp only [unitDivergence_eq_sum, oneCochainsMap_apply, map_sum,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd]

/-- The divergence of a relabelled cochain is the original divergence composed with the
inverse vertex relabelling. -/
@[simp] theorem unitDivergence_oneCochainsRelabel {W : Type*} {H : SimpleGraph W}
    [AddCommGroup A] [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H)
    (c : G.oneCochains (Multiplicative A)) :
    (H.unitDivergence (oneCochainsRelabel (Multiplicative A) e c)).toAdd =
      (G.unitDivergence c).toAdd ∘ e.symm := by
  funext x
  obtain ⟨v, rfl⟩ := e.surjective x
  simp only [Function.comp_apply, RelIso.symm_apply_apply]
  symm
  simp only [unitDivergence_eq_sum, oneCochainsRelabel_apply]
  refine Fintype.sum_equiv (e.mapNeighborSet v) _ _ ?_
  intro w
  rw [← e.mapDart_dartOfNeighborSet v w, ← Hom.mapDart_comp, e.symm_toHom_comp_toHom,
    Hom.mapDart_id]

/-- On a finite simple graph, the unit divergence of the tail-minus-head coboundary of `f`
is the Laplacian applied to `f`. The tail-minus-head cochain is the inverse of
`SimpleGraph.coboundary`, which uses the head-minus-tail convention. -/
theorem unitDivergence_inv_coboundary_eq_lapMatrix_mulVec
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NonAssocRing R] (f : V → R) :
    (G.unitDivergence (G.coboundary (Multiplicative R) (Multiplicative.ofAdd ∘ f))⁻¹).toAdd =
      G.lapMatrix R *ᵥ f := by
  funext v
  have hsum : (∑ w ∈ G.neighborFinset v, (f v - f w)) =
      ∑ w : G.neighborSet v, (f v - f w) :=
    Finset.sum_subtype (G.neighborFinset v) (G.mem_neighborFinset (v := v)) (fun w ↦ f v - f w)
  rw [G.lapMatrix_mulVec_apply', hsum, unitDivergence_eq_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Subgroup.coe_inv, Pi.inv_apply, coboundary_apply, inv_div, toAdd_div, toAdd_ofAdd,
    Function.comp_apply, dartOfNeighborSet_toProd]

/-- On a finite simple graph, the unit divergence of the head-minus-tail coboundary of `f`
is the negative of the Laplacian applied to `f`. -/
theorem unitDivergence_coboundary_eq_neg_lapMatrix_mulVec
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NonAssocRing R] (f : V → R) :
    (G.unitDivergence (G.coboundary (Multiplicative R) (Multiplicative.ofAdd ∘ f))).toAdd =
      -(G.lapMatrix R *ᵥ f) := by
  rw [← G.unitDivergence_inv_coboundary_eq_lapMatrix_mulVec, map_inv, toAdd_inv, neg_neg]

end SimpleGraph
