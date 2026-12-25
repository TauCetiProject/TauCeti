/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.Path.Datum
public import Mathlib.Data.Finset.Update

/-!
# Tuples of edge matrices supported on a finite set of edges

Let `V` be nodes with a rank `r v` at each and `R` a finite ring. A tuple
`S : TauCeti.ThetaLift.PairTuple R r` carries a matrix on every ordered pair of nodes. The
tuples that vanish off a finite set `w` of edges form a finite set
`TauCeti.ThetaLift.tuplesOn w`, over which the sums that build theta periods run.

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
* `TauCeti.ThetaLift.sum_tuplesOn_changeEdgeBases`: invariance under a basis change.
* `TauCeti.ThetaLift.IsPathDatum.sum_changeEdgeBases`: the edge-character factor of a path datum.
* `TauCeti.ThetaLift.card_tuplesOn`: the number of such tuples.

## Attribution

Adapted from `New.Data.tuplesOn`, `New.Data.mem_tuplesOn`, `New.Data.sum_tuplesOn_insert`,
`New.Data.sum_tuplesOn_tupleAction` and `New.Data.IsPathDatum.sum_tupleAction` in
`src/New/Determinant/AuxiliaryForms/PathData.lean` of
[leanprover-community/riemann-hypothesis][source] at `bc0e48a9c6` (Apache 2.0), which descends
from [lsernau/grh-lean](https://github.com/lsernau/grh-lean). There the nodes and edge characters
are those of two grids of theta lifts; here they are parameters.

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Determinant/AuxiliaryForms/PathData.lean
-/

public section

open Matrix Finset Function

namespace TauCeti.ThetaLift

variable {R C V : Type*} [CommRing R] [Fintype R] [DecidableEq V] {r : V → ℕ}

open scoped Classical in
/-- The tuples of edge matrices that vanish outside the finite set `w` of edges: the image of the
tuples defined only on `w`, extended by zero. -/
noncomputable def tuplesOn (w : Finset (V × V)) : Finset (PairTuple R r) :=
  univ.image (updateFinset (0 : PairTuple R r) w)

variable {w : Finset (V × V)} {S : PairTuple R r}

/-- A tuple is supported on `w` exactly when its matrix on every edge outside `w` is zero. -/
theorem mem_tuplesOn : S ∈ tuplesOn (R := R) (r := r) w ↔ ∀ e ∉ w, S e = 0 := by
  classical
  simp only [tuplesOn, mem_image, mem_univ, true_and]
  refine ⟨?_, fun hS ↦ ⟨fun e ↦ S e, funext fun e ↦ ?_⟩⟩
  · rintro ⟨x, rfl⟩ e he
    simp [updateFinset_def, he]
  · by_cases he : e ∈ w <;> simp [updateFinset_def, he, hS e]

/-- The only tuple supported on no edges is the zero tuple. -/
@[simp] theorem tuplesOn_empty : tuplesOn (R := R) (r := r) (∅ : Finset (V × V)) = {0} := by
  ext S
  simp [mem_tuplesOn, funext_iff]

/-- A sum over the tuples supported on `insert e w`, for an edge `e ∉ w`, is a sum over the tuples
supported on `w` and over the matrix placed on `e`. -/
theorem sum_tuplesOn_insert {e : V × V} (he : e ∉ w) {M : Type*} [AddCommMonoid M]
    (F : PairTuple R r → M) :
    ∑ S ∈ tuplesOn (R := R) (r := r) (insert e w), F S =
      ∑ S ∈ tuplesOn (R := R) (r := r) w,
        ∑ y : Matrix (Fin (r e.2)) (Fin (r e.1)) R, F (update S e y) := by
  classical
  rw [← sum_product']
  -- Split the matrix on `e` off a tuple; the inverse map puts it back.
  refine sum_nbij' (fun S ↦ (update S e 0, S e)) (fun p ↦ update p.1 e p.2)
    (fun S hS ↦ ?_) (fun p hp ↦ ?_) (fun S _ ↦ by rw [update_idem, update_eq_self])
    (fun p hp ↦ ?_) fun S _ ↦ by rw [update_idem, update_eq_self]
  · refine mem_product.2 ⟨mem_tuplesOn.2 fun e' he' ↦ ?_, mem_univ _⟩
    -- the goal is the first component of the image pair, `update S e 0`, at the edge `e'`
    change update S e 0 e' = 0
    rcases eq_or_ne e' e with rfl | hne
    · simp
    · rw [update_of_ne hne, mem_tuplesOn.1 hS e' (by rw [mem_insert, not_or]; exact ⟨hne, he'⟩)]
  · refine mem_tuplesOn.2 fun e' he' ↦ ?_
    rw [mem_insert, not_or] at he'
    rw [update_of_ne he'.1, mem_tuplesOn.1 (mem_product.1 hp).1 e' he'.2]
  · obtain ⟨S₀, y⟩ := p
    have hS₀ : S₀ e = 0 := mem_tuplesOn.1 (mem_product.1 hp).1 e he
    simp only [update_idem, update_self, Prod.mk.injEq, and_true]
    rw [← hS₀, update_eq_self]

/-- A sum over the tuples supported on `w` is unchanged when every tuple is moved by a basis
change `g` at the nodes. -/
theorem sum_tuplesOn_changeEdgeBases (g : ∀ v, GL (Fin (r v)) R) {M : Type*} [AddCommMonoid M]
    (F : PairTuple R r → M) :
    ∑ S ∈ tuplesOn (R := R) (r := r) w, F (changeEdgeBases Prod.fst Prod.snd g S) =
      ∑ S ∈ tuplesOn (R := R) (r := r) w, F S := by
  classical
  -- A basis change keeps the support, with inverse the opposite basis change.
  have h_mem (g : ∀ v, GL (Fin (r v)) R) (S : PairTuple R r)
      (hS : S ∈ tuplesOn (R := R) (r := r) w) :
      changeEdgeBases Prod.fst Prod.snd g S ∈ tuplesOn (R := R) (r := r) w :=
    mem_tuplesOn.2 fun e he ↦ by simp [mem_tuplesOn.1 hS e he]
  exact sum_nbij' (changeEdgeBases Prod.fst Prod.snd g) (changeEdgeBases Prod.fst Prod.snd g⁻¹)
    (h_mem g) (h_mem g⁻¹) (fun S _ ↦ by simp) (fun S _ ↦ by simp) fun _ _ ↦ rfl

variable [CommSemiring C] {G : Subgroup (∀ v, GL (Fin (r v)) R)} {χ : V × V → MulChar R C}
  {vertical : Set (V × V)} {N : ℕ} {Ψ : PairTuple R r → C}

/-- For a path datum `Ψ` on the edges `w` and an admissible family `g`, the sum over the tuples
supported on `w` of `Ψ S * f (changeEdgeBases g S)` is the product `edgeCharProd χ g w` of the edge
characters times the sum of `Ψ S * f S`. -/
theorem IsPathDatum.sum_changeEdgeBases (hΨ : IsPathDatum G χ vertical N w Ψ)
    {g : ∀ v, GL (Fin (r v)) R} (hg : g ∈ G) (f : PairTuple R r → C) :
    ∑ S ∈ tuplesOn (R := R) (r := r) w, Ψ S * f (changeEdgeBases Prod.fst Prod.snd g S) =
      edgeCharProd χ g w * ∑ S ∈ tuplesOn (R := R) (r := r) w, Ψ S * f S := by
  simp_rw [← sum_tuplesOn_changeEdgeBases g fun S ↦ Ψ S * f S, mul_sum, ← mul_assoc,
    hΨ.edgeCharProd_mul_apply_changeEdgeBases g hg]

/-- The number of tuples supported on `w` is the product, over the edges of `w`, of the number of
matrices on each edge. -/
theorem card_tuplesOn (w : Finset (V × V)) :
    (tuplesOn (R := R) (r := r) w).card =
      ∏ e ∈ w, Fintype.card (Matrix (Fin (r e.2)) (Fin (r e.1)) R) := by
  classical
  have hinj : Function.Injective (updateFinset (0 : PairTuple R r) w) := fun y y' h ↦ by
    funext i
    have h2 := congrFun h i.val
    have e1 : updateFinset (0 : PairTuple R r) w y i.val = y i := by
      simp [updateFinset_def, i.property]
    have e2 : updateFinset (0 : PairTuple R r) w y' i.val = y' i := by
      simp [updateFinset_def, i.property]
    rwa [e1, e2] at h2
  rw [tuplesOn, card_image_of_injective _ hinj, card_univ, Fintype.card_pi]
  exact prod_coe_sort w fun e ↦ Fintype.card (Matrix (Fin (r e.2)) (Fin (r e.1)) R)

end TauCeti.ThetaLift
