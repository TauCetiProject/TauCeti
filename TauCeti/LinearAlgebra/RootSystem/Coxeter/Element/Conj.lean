/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.CoxeterElement
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Conjugacy of the Coxeter elements of a Weyl group

The Dynkin diagram of a base of a finite reduced crystallographic root system is a forest
(`RootPairing.isAcyclic_graph_coxeterMatrixOfBase`), so the conjugacy of Coxeter elements on a
forest (`CoxeterSystem.isConj_wordProd_of_perm`) applies to the Coxeter system
`TauCeti.weylCoxeterSystem` of the Weyl group: for a base `b`, any two orderings of the same set of
distinct simple reflections of `b` have conjugate products in the Weyl group. In particular all
Coxeter elements of `b` are conjugate, so their common order and their eigenvalues on the
reflection representation depend only on `b`.

## Main results

* `RootPairing.isConj_wordProd_of_perm`: for a reduced root system, rearranging a product of
  distinct simple reflections of a base `b` gives a conjugate element of the Weyl group; in
  particular all Coxeter elements of `b` are conjugate.
* `RootPairing.orderOf_wordProd_eq_of_perm`: all Coxeter elements of `b` have the same order.
* `RootPairing.orderOf_bipartiteCoxeterElement_eq_orderOf_wordProd`: the bipartite Coxeter element
  of `b` has the order of every Coxeter element of `b`.
* `RootPairing.isConj_bipartiteCoxeterElement_of_isAcyclic`,
  `RootPairing.isConj_of_isCoxeterElement_of_isAcyclic`, `RootPairing.isConj_of_isCoxeterElement`:
  element-level conjugacy of Coxeter elements of `b` (assuming `IsAcyclic` or `[P.IsRootSystem]`).
* `RootPairing.orderOf_eq_of_isCoxeterElement_of_isAcyclic`,
  `RootPairing.orderOf_eq_of_isCoxeterElement`: equality of orders of Coxeter elements.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, no. 1, and Ch. VI, §4.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  § 3.16.
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
  (b : P.Base)

/-- **The Coxeter elements of a Weyl group are conjugate.** For a base of a finite reduced
crystallographic root system, rearranging a word in the simple reflections with no repeated letter
gives a conjugate element of the Weyl group. In particular any two products of all the simple
reflections, each exactly once, are conjugate. -/
theorem isConj_wordProd_of_perm [P.IsRootSystem] [P.IsReduced] {l l' : List b.support}
    (hl : l.Nodup) (h : l.Perm l') : IsConj (wordProd P b l) (wordProd P b l') := by
  rw [← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_wordProd]
  exact (weylCoxeterSystem P b).isConj_wordProd_of_perm hl
    ((isAcyclic_graph_coxeterMatrixOfBase P b).induce _) h

/-- **The Coxeter elements of a Weyl group have the same order.** For a base of a finite reduced
crystallographic root system, rearranging a word in the simple reflections with no repeated letter
does not change the order of the element it spells. -/
theorem orderOf_wordProd_eq_of_perm [P.IsRootSystem] [P.IsReduced] {l l' : List b.support}
    (hl : l.Nodup) (h : l.Perm l') : orderOf (wordProd P b l) = orderOf (wordProd P b l') :=
  (P.isConj_wordProd_of_perm b hl h).orderOf_eq

/-- **The bipartite Coxeter element has the order of every Coxeter element.** For a base of a
finite reduced crystallographic root system and any colouring of its Dynkin diagram, the bipartite
Coxeter element has the same order as the product of all the simple reflections, each exactly once,
in any order. -/
theorem orderOf_bipartiteCoxeterElement_eq_orderOf_wordProd [P.IsRootSystem] [P.IsReduced]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {l : List b.support} (hl : l.Nodup)
    (hl' : ∀ i, i ∈ l) :
    orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = orderOf (wordProd P b l) := by
  obtain ⟨l₁, l₂, -, -, hnd, hall, hw⟩ :=
    (weylCoxeterSystem P b).exists_wordProd_eq_bipartiteCoxeterElement c
  rw [← hw, weylCoxeterSystem_wordProd]
  exact P.orderOf_wordProd_eq_of_perm b hnd
    ((List.perm_ext_iff_of_nodup hnd hl).mpr fun i ↦ iff_of_true (hall i) (hl' i))

/-- When the Dynkin diagram of `b` is acyclic, every Coxeter element is conjugate to the bipartite
Coxeter element of any two-colouring of the diagram. -/
theorem isConj_bipartiteCoxeterElement_of_isAcyclic [P.IsReduced]
    (hacyc : (coxeterMatrixOfBase P b).graph.IsAcyclic)
    (col : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    IsConj c ((weylCoxeterSystem P b).bipartiteCoxeterElement col) := by
  obtain ⟨l, hnd, hall, rfl⟩ := (b.isCoxeterElement_iff c).mp hc
  rw [← weylCoxeterSystem_wordProd]
  exact (weylCoxeterSystem P b).isConj_wordProd_bipartiteCoxeterElement hacyc col hnd hall

/-- When the Dynkin diagram of `b` is acyclic, any two Coxeter elements of `b` are conjugate. -/
theorem isConj_of_isCoxeterElement_of_isAcyclic [P.IsReduced]
    (hacyc : (coxeterMatrixOfBase P b).graph.IsAcyclic)
    {c₁ c₂ : P.weylGroup} (hc₁ : b.IsCoxeterElement c₁) (hc₂ : b.IsCoxeterElement c₂) :
    IsConj c₁ c₂ := by
  obtain ⟨l₁, hnd₁, hall₁, rfl⟩ := (b.isCoxeterElement_iff c₁).mp hc₁
  obtain ⟨l₂, hnd₂, hall₂, rfl⟩ := (b.isCoxeterElement_iff c₂).mp hc₂
  rw [← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_wordProd]
  exact (weylCoxeterSystem P b).isConj_wordProd_of_perm hnd₁ (hacyc.induce _)
    ((List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun i ↦ iff_of_true (hall₁ i) (hall₂ i))

/-- Any two Coxeter elements of a base of a finite reduced crystallographic root system are
conjugate. -/
theorem isConj_of_isCoxeterElement [P.IsRootSystem] [P.IsReduced]
    {c₁ c₂ : P.weylGroup} (hc₁ : b.IsCoxeterElement c₁) (hc₂ : b.IsCoxeterElement c₂) :
    IsConj c₁ c₂ :=
  P.isConj_of_isCoxeterElement_of_isAcyclic b (isAcyclic_graph_coxeterMatrixOfBase P b) hc₁ hc₂

/-- When the Dynkin diagram of `b` is acyclic, any two Coxeter elements of `b` have the same
order. -/
theorem orderOf_eq_of_isCoxeterElement_of_isAcyclic [P.IsReduced]
    (hacyc : (coxeterMatrixOfBase P b).graph.IsAcyclic)
    {c₁ c₂ : P.weylGroup} (hc₁ : b.IsCoxeterElement c₁) (hc₂ : b.IsCoxeterElement c₂) :
    orderOf c₁ = orderOf c₂ :=
  (P.isConj_of_isCoxeterElement_of_isAcyclic b hacyc hc₁ hc₂).orderOf_eq

/-- Any two Coxeter elements of a base of a finite reduced crystallographic root system have the
same order. -/
theorem orderOf_eq_of_isCoxeterElement [P.IsRootSystem] [P.IsReduced]
    {c₁ c₂ : P.weylGroup} (hc₁ : b.IsCoxeterElement c₁) (hc₂ : b.IsCoxeterElement c₂) :
    orderOf c₁ = orderOf c₂ :=
  (P.isConj_of_isCoxeterElement b hc₁ hc₂).orderOf_eq

end RootPairing
