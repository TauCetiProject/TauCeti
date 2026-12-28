/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.Path.Datum
import TauCeti.Data.Finset.Update

/-!
# Tuples of edge matrices supported on a finite set of edges

Let `V` be nodes with a rank `r v` at each, let `p q : E → V` give the endpoints of the edges and
let `R` be a finite ring. A tuple `S : TauCeti.ThetaLift.EdgeTuple R r p q` carries a matrix on
every edge. The tuples that vanish off a finite set `w` of edges form a finite set
`TauCeti.ThetaLift.tuplesOn R r p q w`, over which the sums that build theta periods run; for these
the edges are the ordered pairs of nodes (`TauCeti.ThetaLift.PairTuple`).

The central fact is that summing over the tuples on `insert e w` splits off a free sum over the
matrix on the new edge `e` (`TauCeti.ThetaLift.sum_tuplesOn_insert`). Iterating it rewrites a
sum over the tuples on a path as an iterated sum over the matrices of its edges, which is how the
exchange identity at a turn and the periods of a path datum are computed. Two further facts record
that such a sum is unchanged by a basis change at the nodes
(`TauCeti.ThetaLift.sum_tuplesOn_changeEdgeBases`), so that a path datum, which transforms by the
edge characters, pulls its sum through a basis change up to that factor
(`TauCeti.ThetaLift.IsPathDatum.sum_changeEdgeBases`).

## Main definitions

* `TauCeti.ThetaLift.tuplesOn`: the tuples supported on a finite set of edges.

## Main results

* `TauCeti.ThetaLift.mem_tuplesOn`: membership is vanishing off the edges.
* `TauCeti.ThetaLift.sum_tuplesOn_insert`: splitting off the matrix on one edge.
* `TauCeti.ThetaLift.card_tuplesOn`: the number of such tuples.
* `TauCeti.ThetaLift.changeEdgeBases_mem_tuplesOn_iff`: a basis change preserves the support.
* `TauCeti.ThetaLift.sum_tuplesOn_changeEdgeBases`: invariance under a basis change.
* `TauCeti.ThetaLift.IsPathDatum.sum_changeEdgeBases`: the edge-character factor of a path datum.

## Attribution

Adapted from `New.Data.tuplesOn`, `New.Data.mem_tuplesOn`, `New.Data.sum_tuplesOn_insert`,
`New.Data.sum_tuplesOn_tupleAction` and `New.Data.IsPathDatum.sum_tupleAction` in
`src/New/Determinant/AuxiliaryForms/PathData.lean` of
[leanprover-community/riemann-hypothesis][source] at `bc0e48a9c6` (Apache 2.0), which descends
from [lsernau/grh-lean](https://github.com/lsernau/grh-lean). There the nodes and edge characters
are those of two grids of theta lifts; here they are parameters, and the edges are arbitrary.

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Determinant/AuxiliaryForms/PathData.lean
-/

public section

open Matrix Finset Function

namespace TauCeti.ThetaLift

variable {R C V E : Type*} {r : V → ℕ} {p q : E → V} {w : Finset E}

section Zero

variable [Zero R]

variable (R r p q) in
/-- The tuples of edge matrices that vanish outside the finite set `w` of edges. -/
noncomputable def tuplesOn [Finite R] (w : Finset E) : Finset (EdgeTuple R r p q) :=
  (w.finite_setOf_forall_notMem_eq (0 : EdgeTuple R r p q)).toFinset

/-- A tuple is supported on `w` exactly when its matrix on every edge outside `w` is zero. -/
@[simp] theorem mem_tuplesOn [Finite R] {S : EdgeTuple R r p q} :
    S ∈ tuplesOn R r p q w ↔ ∀ e ∉ w, S e = 0 :=
  Set.Finite.mem_toFinset _

/-- The only tuple supported on no edges is the zero tuple. -/
@[simp] theorem tuplesOn_empty [Finite R] : tuplesOn R r p q ∅ = {0} := by
  ext S
  simp [funext_iff]

/-- A sum over the tuples supported on `insert e w`, for an edge `e ∉ w`, is a sum over the tuples
supported on `w` and over the matrix placed on `e`. -/
theorem sum_tuplesOn_insert [Fintype R] [DecidableEq E] {e : E} (he : e ∉ w) {M : Type*}
    [AddCommMonoid M] (F : EdgeTuple R r p q → M) :
    ∑ S ∈ tuplesOn R r p q (insert e w), F S =
      ∑ S ∈ tuplesOn R r p q w,
        ∑ y : Matrix (Fin (r (q e))) (Fin (r (p e))) R, F (update S e y) :=
  sum_toFinset_setOf_forall_notMem_eq_insert he 0 F

/-- The number of tuples supported on `w` is the product, over the edges of `w`, of the number of
matrices on each edge. -/
@[simp] theorem card_tuplesOn [Fintype R] (w : Finset E) :
    (tuplesOn R r p q w).card =
      ∏ e ∈ w, Fintype.card (Matrix (Fin (r (q e))) (Fin (r (p e))) R) :=
  (card_toFinset_setOf_forall_notMem_eq w 0).trans
    (prod_coe_sort w fun e ↦ Fintype.card (Matrix (Fin (r (q e))) (Fin (r (p e))) R))

end Zero

variable [CommRing R] [Finite R]

/-- A basis change `g` at the nodes preserves and reflects being supported on `w`. It takes priority
over `mem_tuplesOn`, so that `simp` removes the basis change before unfolding membership. -/
@[simp high] theorem changeEdgeBases_mem_tuplesOn_iff (g : ∀ v, GL (Fin (r v)) R)
    {S : EdgeTuple R r p q} :
    changeEdgeBases p q g S ∈ tuplesOn R r p q w ↔ S ∈ tuplesOn R r p q w := by
  have h (g : ∀ v, GL (Fin (r v)) R) {S : EdgeTuple R r p q} (hS : S ∈ tuplesOn R r p q w) :
      changeEdgeBases p q g S ∈ tuplesOn R r p q w :=
    mem_tuplesOn.2 fun e he ↦ by simp [mem_tuplesOn.1 hS e he]
  exact ⟨fun hS ↦ by simpa using h g⁻¹ hS, h g⟩

/-- A sum over the tuples supported on `w` is unchanged when every tuple is moved by a basis
change `g` at the nodes. -/
theorem sum_tuplesOn_changeEdgeBases (g : ∀ v, GL (Fin (r v)) R) {M : Type*} [AddCommMonoid M]
    (F : EdgeTuple R r p q → M) :
    ∑ S ∈ tuplesOn R r p q w, F (changeEdgeBases p q g S) = ∑ S ∈ tuplesOn R r p q w, F S :=
  sum_nbij' (changeEdgeBases p q g) (changeEdgeBases p q g⁻¹)
    (fun _ ↦ (changeEdgeBases_mem_tuplesOn_iff g).2)
    (fun _ ↦ (changeEdgeBases_mem_tuplesOn_iff g⁻¹).2)
    (fun S _ ↦ by simp) (fun S _ ↦ by simp) fun _ _ ↦ rfl

variable [CommSemiring C] {G : Subgroup (∀ v, GL (Fin (r v)) R)} {χ : V × V → MulChar R C}
  {vertical : Set (V × V)} {N : ℕ} {w : Finset (V × V)} {Ψ : PairTuple R r → C}

/-- For a path datum `Ψ` on the edges `w` and an admissible family `g`, the sum over the tuples
supported on `w` of `Ψ S * f (changeEdgeBases g S)` is the product `edgeCharProd χ g w` of the edge
characters times the sum of `Ψ S * f S`. -/
theorem IsPathDatum.sum_changeEdgeBases (hΨ : IsPathDatum G χ vertical N w Ψ)
    {g : ∀ v, GL (Fin (r v)) R} (hg : g ∈ G) (f : PairTuple R r → C) :
    ∑ S ∈ tuplesOn R r Prod.fst Prod.snd w, Ψ S * f (changeEdgeBases Prod.fst Prod.snd g S) =
      edgeCharProd χ g w * ∑ S ∈ tuplesOn R r Prod.fst Prod.snd w, Ψ S * f S := by
  simp_rw [← sum_tuplesOn_changeEdgeBases g fun S ↦ Ψ S * f S, mul_sum, ← mul_assoc,
    hΨ.edgeCharProd_mul_apply_changeEdgeBases g hg]

end TauCeti.ThetaLift
