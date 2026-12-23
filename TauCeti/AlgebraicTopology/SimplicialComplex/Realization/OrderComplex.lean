/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# Points of the realization of an order complex

The vertices at which a point of the realization of an order complex has a nonzero barycentric
coordinate form a nonempty finite chain. So there is a greatest such vertex, and over a partial
order these vertices can be listed in strictly decreasing order. Such lists are used to define maps
out of the realization by iterated coning.

## Main results

* `AbstractSimplicialComplex.Realization.exists_isGreatest_ne_zero`: the greatest vertex with a
  nonzero coordinate.
* `AbstractSimplicialComplex.Realization.exists_pairwise_gt_mem_iff_ne_zero`: the vertices with a
  nonzero coordinate, listed in strictly decreasing order.
-/

public section

open TauCeti.AbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Among the vertices at which a point of the realization of an order complex has a nonzero
coordinate there is a greatest one. -/
theorem Realization.exists_isGreatest_ne_zero {P : Type*} [Preorder P]
    (x : Realization (orderComplex P)) : ∃ p, IsGreatest {q | x.val q ≠ 0} p := by
  have hs : {q | x.val q ≠ 0} = (x.val.support : Set P) := by
    ext q
    exact Finsupp.mem_support_iff.symm
  rw [hs]
  exact exists_isGreatest_of_mem_orderComplex (support_mem _ x)

/-- The vertices at which a point of the realization of the order complex of a partial order has a
nonzero coordinate can be listed in strictly decreasing order. The list is nonempty, and the
coordinates at its entries are positive. -/
theorem Realization.exists_pairwise_gt_mem_iff_ne_zero {P : Type*} [PartialOrder P]
    (x : Realization (orderComplex P)) :
    ∃ l : List P, l.Pairwise (· > ·) ∧ l ≠ [] ∧ (∀ p, p ∈ l ↔ x.val p ≠ 0) ∧
      ∀ p ∈ l, 0 < x.val p := by
  obtain ⟨l, hl, hmem⟩ := exists_pairwise_gt_of_mem_orderComplex (support_mem _ x)
  simp only [Finsupp.mem_support_iff] at hmem
  obtain ⟨p, hp⟩ := support_nonempty _ x
  exact ⟨l, hl, List.ne_nil_of_mem ((hmem p).2 (Finsupp.mem_support_iff.1 hp)), hmem,
    fun p hp ↦ (Realization.nonneg _ x p).lt_of_ne' ((hmem p).1 hp)⟩

end AbstractSimplicialComplex
