/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

import TauCeti.Order.Chain

/-!
# Dual cells of the realization of an order complex

For a preorder `P`, the support of a point `x` of the realization `|Δ P|` of the order
complex is a finite nonempty chain, so it has a least element; the *least vertex*
`x.leastVertex` is a chosen one. The *dual cell* `dualCell p` of `p : P` is the set of points
whose least vertex is `p`. The dual cells partition `|Δ P|`, and the dual cell of `p` contains the
vertex `p`. For a partial order the least element of the support is unique (`eq_leastVertex`), so
no choice is involved and the dual cell of `p` is the union of the open simplices of the chains
with least element `p` (`mem_dualCell_iff`); in a preorder a chain can have several least elements,
and the choice decides which dual cell its open simplex lies in.

Dually, the support of a point has a greatest element (`Realization.exists_isGreatest_ne_zero`),
and for a partial order it can be listed in strictly decreasing order
(`Realization.exists_pairwise_gt_mem_iff_ne_zero`). Such lists are used to define maps out of the
realization by iterated coning.

For a set `A ⊆ P`, the union of the dual cells of the elements of `A` is the preimage
`Realization.leastVertex ⁻¹' A`. For an upper set it is the realization of the full subcomplex on
`A`, the points supported in `A` (`IsUpperSet.preimage_leastVertex_eq`), so it is closed, and
compact when `A` is finite (in particular when `P` is finite); for a lower set it is open. For a
partial order, the closure of the dual cell of `p` is the realization of the full subcomplex on
`Ici p` (`closure_dualCell`).

For the face poset of a simplicial complex ordered by inclusion, `|Δ P|` is the barycentric
subdivision and the dual cell of a face `σ` is its dual cell in the classical sense; ordered by
reverse inclusion, it is the open simplex of `σ`.

## Main declarations

* `AbstractSimplicialComplex.Realization.leastVertex`, `leastVertex_mem_support`,
  `leastVertex_le`, `eq_leastVertex`.
* `AbstractSimplicialComplex.Realization.exists_isGreatest_ne_zero`: the greatest vertex with a
  nonzero coordinate.
* `AbstractSimplicialComplex.Realization.exists_pairwise_gt_mem_iff_ne_zero`: the vertices with a
  nonzero coordinate, listed in strictly decreasing order.
* `TauCeti.AbstractSimplicialComplex.leastVertex_vertex`, `dualCell`, `mem_dualCell_iff`,
  `pairwise_disjoint_dualCell`, `iUnion_dualCell`.
* `IsUpperSet.preimage_leastVertex_eq`, `IsUpperSet.isClosed_preimage_leastVertex`,
  `IsUpperSet.isCompact_preimage_leastVertex`, `IsLowerSet.isOpen_preimage_leastVertex`.
* `TauCeti.AbstractSimplicialComplex.closure_dualCell`.

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
* Y. Wei, *Framed combinatorial constructions of embedded manifolds*, transfer thesis (adapted
  from the order-cell structure of the realization of a truss bundle).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike TauCeti.AbstractSimplicialComplex

namespace AbstractSimplicialComplex

namespace Realization

section Preorder

variable {P : Type*} [Preorder P]

/-- The support of a point of the realization of an order complex is a chain. -/
theorem isChain_support (x : Realization (orderComplex P)) :
    IsChain (· ≤ ·) (x.val.support : Set P) :=
  (mem_orderComplex_iff.mp (support_mem _ x)).2

/-- The **least vertex** of a point of the realization of an order complex: a chosen least element
of its support, which is a finite nonempty chain. For a partial order it is the unique least
element (`AbstractSimplicialComplex.Realization.eq_leastVertex`); in a preorder the support can
have several least elements. -/
def leastVertex (x : Realization (orderComplex P)) : P :=
  (x.isChain_support.exists_isLeast x.val.support.finite_toSet
    (Finset.coe_nonempty.mpr (support_nonempty _ x))).choose

/-- The least vertex of a point lies in its support. -/
theorem leastVertex_mem_support (x : Realization (orderComplex P)) :
    x.leastVertex ∈ x.val.support :=
  (x.isChain_support.exists_isLeast x.val.support.finite_toSet
    (Finset.coe_nonempty.mpr (support_nonempty _ x))).choose_spec.1

/-- The least vertex of a point is less than or equal to every vertex in its support. -/
theorem leastVertex_le (x : Realization (orderComplex P)) {q : P} (hq : q ∈ x.val.support) :
    x.leastVertex ≤ q :=
  (x.isChain_support.exists_isLeast x.val.support.finite_toSet
    (Finset.coe_nonempty.mpr (support_nonempty _ x))).choose_spec.2 hq

/-- Among the vertices at which a point of the realization of an order complex has a nonzero
coordinate there is a greatest one. -/
theorem exists_isGreatest_ne_zero (x : Realization (orderComplex P)) :
    ∃ p, IsGreatest {q | x.val q ≠ 0} p := by
  have hs : {q | x.val q ≠ 0} = (x.val.support : Set P) := by
    ext q
    exact Finsupp.mem_support_iff.symm
  rw [hs]
  exact exists_isGreatest_of_mem_orderComplex (support_mem _ x)

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- A support vertex below every support vertex is the least vertex. -/
theorem eq_leastVertex (x : Realization (orderComplex P)) {p : P} (hp : p ∈ x.val.support)
    (h : ∀ q ∈ x.val.support, p ≤ q) : p = x.leastVertex :=
  le_antisymm (h _ x.leastVertex_mem_support) (x.leastVertex_le hp)

/-- The vertices at which a point of the realization of the order complex of a partial order has a
nonzero coordinate can be listed in strictly decreasing order. The list is nonempty, and the
coordinates at its entries are positive. -/
theorem exists_pairwise_gt_mem_iff_ne_zero (x : Realization (orderComplex P)) :
    ∃ l : List P, l.Pairwise (· > ·) ∧ l ≠ [] ∧ (∀ p, p ∈ l ↔ x.val p ≠ 0) ∧
      ∀ p ∈ l, 0 < x.val p := by
  obtain ⟨l, hl, hmem⟩ := exists_pairwise_gt_of_mem_orderComplex (support_mem _ x)
  simp only [Finsupp.mem_support_iff] at hmem
  obtain ⟨p, hp⟩ := support_nonempty _ x
  exact ⟨l, hl, List.ne_nil_of_mem ((hmem p).2 (Finsupp.mem_support_iff.1 hp)), hmem,
    fun p hp ↦ (Realization.nonneg _ x p).lt_of_ne' ((hmem p).1 hp)⟩

end PartialOrder

end Realization

end AbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex _root_.AbstractSimplicialComplex.Realization

section Preorder

variable {P : Type*} [Preorder P]

/-- The least vertex of the vertex `p` is `p`. -/
@[simp]
theorem leastVertex_vertex (p : P) : (vertex (orderComplex P) p).leastVertex = p := by
  classical
  simpa using (vertex (orderComplex P) p).leastVertex_mem_support

/-- Every element of `P` is the least vertex of some point of the realization. -/
theorem leastVertex_surjective :
    Function.Surjective (Realization.leastVertex : Realization (orderComplex P) → P) :=
  fun p => ⟨_, leastVertex_vertex p⟩

/-- The **dual cell** of `p` in the realization of the order complex of `P`: the points whose
least vertex is `p`. For a partial order it is the union of the open simplices of the chains with
least element `p` (`TauCeti.AbstractSimplicialComplex.mem_dualCell_iff`); in a preorder a point
whose support has several least elements lies only in the dual cell of the chosen one. -/
def dualCell (p : P) : Set (Realization (orderComplex P)) :=
  {x | x.leastVertex = p}

/-- A point lies in the dual cell of `p` exactly when its least vertex is `p`. -/
@[simp]
theorem mem_dualCell {p : P} {x : Realization (orderComplex P)} :
    x ∈ dualCell p ↔ x.leastVertex = p :=
  Iff.rfl

/-- The fiber of `leastVertex` over `p` is the dual cell of `p`. -/
theorem preimage_leastVertex_singleton (p : P) :
    Realization.leastVertex ⁻¹' {p} = dualCell (P := P) p := by
  ext x
  exact mem_dualCell.symm

/-- The dual cells are pairwise disjoint. -/
theorem pairwise_disjoint_dualCell :
    Pairwise fun p q : P => Disjoint (dualCell p) (dualCell q) := by
  simpa only [Function.onFun, preimage_leastVertex_singleton] using
    pairwise_disjoint_fiber (Realization.leastVertex : Realization (orderComplex P) → P)

/-- The dual cells cover the realization of the order complex. -/
@[simp]
theorem iUnion_dualCell : ⋃ p : P, dualCell p = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x.leastVertex, rfl⟩

/-- On an upper set `A`, the union of the dual cells of the elements of `A` is the realization of
the full subcomplex on `A`, the points supported in `A`. -/
theorem _root_.IsUpperSet.preimage_leastVertex_eq {A : Set P} (hA : IsUpperSet A) :
    Realization.leastVertex ⁻¹' A =
      {x : Realization (orderComplex P) | (x.val.support : Set P) ⊆ A} := by
  ext x
  exact ⟨fun h _ hq => hA (x.leastVertex_le hq) h, fun h => h x.leastVertex_mem_support⟩

/-- The union of the dual cells of the elements of an upper set is closed. -/
theorem _root_.IsUpperSet.isClosed_preimage_leastVertex {A : Set P} (hA : IsUpperSet A) :
    IsClosed (Realization.leastVertex ⁻¹' A : Set (Realization (orderComplex P))) :=
  hA.preimage_leastVertex_eq ▸ isClosed_setOf_support_subset _ A

/-- The union of the dual cells of the elements of a finite upper set is compact. -/
theorem _root_.IsUpperSet.isCompact_preimage_leastVertex {A : Set P} (hA : IsUpperSet A)
    (hfin : A.Finite) :
    IsCompact (Realization.leastVertex ⁻¹' A : Set (Realization (orderComplex P))) :=
  hA.preimage_leastVertex_eq ▸ isCompact_setOf_support_subset _ A hfin

/-- The union of the dual cells of the elements of a lower set is open. -/
theorem _root_.IsLowerSet.isOpen_preimage_leastVertex {A : Set P} (hA : IsLowerSet A) :
    IsOpen (Realization.leastVertex ⁻¹' A : Set (Realization (orderComplex P))) := by
  rw [← isClosed_compl_iff, ← preimage_compl]
  exact hA.compl.isClosed_preimage_leastVertex

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- A point lies in the dual cell of `p` exactly when `p` is the least element of its support. -/
theorem mem_dualCell_iff {p : P} {x : Realization (orderComplex P)} :
    x ∈ dualCell p ↔ p ∈ x.val.support ∧ ∀ q ∈ x.val.support, p ≤ q :=
  mem_dualCell.trans ⟨fun h => h ▸ ⟨x.leastVertex_mem_support, fun _ => x.leastVertex_le⟩,
    fun h => (x.eq_leastVertex h.1 h.2).symm⟩

/-! ### The closure of a dual cell -/

-- Every point supported in `Ici p` is a limit of points of `dualCell p`, sliding towards `p`.
private theorem setOf_support_subset_Ici_subset_closure_dualCell (p : P) :
    {x : Realization (orderComplex P) | (x.val.support : Set P) ⊆ Ici p} ⊆
      closure (dualCell p) := by
  classical
  intro x hx
  have hσ : insert p x.val.support ∈ orderComplex P :=
    mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, by
      rw [Finset.coe_insert]
      exact x.isChain_support.insert fun _ hb _ => Or.inl (hx hb)⟩
  let σ : Face (orderComplex P) := ⟨_, hσ⟩
  let x' : StandardSimplex σ.val :=
    ⟨x.val, Realization.mem_convexHull_of_support_subset _ x (Finset.subset_insert _ _)⟩
  let b : StandardSimplex σ.val := ⟨Finsupp.single p 1, subset_convexHull ℝ _
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_insert_self _ _, rfl⟩))⟩
  let γ : unitInterval → Realization (orderComplex P) := fun t =>
    faceInclusion _ σ (StandardSimplex.lineMap x' b t)
  have hγ : Continuous γ :=
    (continuous_faceInclusion _ σ).comp (StandardSimplex.continuous_lineMap _ _)
  have h0 : γ 0 = x := Subtype.ext (by simp [γ, x'])
  have hpos : γ '' Ioi 0 ⊆ dualCell p := by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_dualCell_iff.mpr ⟨?_, fun q hq => ?_⟩
    · have hval : (γ t).val p = (1 - (t : ℝ)) * x.val p + t := by
        simp only [γ, faceInclusion_val]
        simpa [b] using StandardSimplex.lineMap_apply x' b t p
      rw [Finsupp.mem_support_iff, hval]
      have := mul_nonneg (unitInterval.one_sub_nonneg t) (x.nonneg _ p)
      linarith [unitInterval.coe_pos.mpr ht]
    · simp only [γ, faceInclusion_val] at hq
      rcases Finset.mem_insert.mp (StandardSimplex.support_subset _ hq) with rfl | hq'
      · exact le_rfl
      · exact hx hq'
  rw [← h0]
  exact closure_mono hpos (hγ.continuousWithinAt.mem_closure_image
    (by rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact self_mem_Ici))

/-- The closure of the dual cell of `p` is the realization of the full subcomplex on `Ici p`. -/
theorem closure_dualCell (p : P) :
    closure (dualCell p) =
      {x : Realization (orderComplex P) | (x.val.support : Set P) ⊆ Ici p} := by
  refine (closure_minimal ?_ (isClosed_setOf_support_subset _ _)).antisymm
    (setOf_support_subset_Ici_subset_closure_dualCell p)
  intro x hx q hq
  exact mem_dualCell.mp hx ▸ x.leastVertex_le hq

end PartialOrder

end TauCeti.AbstractSimplicialComplex
